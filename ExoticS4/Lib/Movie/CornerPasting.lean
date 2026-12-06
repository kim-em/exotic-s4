/-
Compatible open extensions of actual cuts through a hierarchy (F l.596–605, 698–713).
-/
module

public import ExoticS4.Lib.Movie.CollaredPasting
import ExoticS4.Lib.Lasagna.Compress

/-!
# Open extensions of the caps of a cut filling

An actual cut starts with one ambient filling. Thicken the closed cap regions
simultaneously, keeping their overlaps in the prescribed open seam regions and
excluding every input ball assigned to another cap. The continuations then read
one and the same ambient framed germ, even at an intersection of many seams.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric
open scoped Manifold ContDiff Topology

/-- F l.709–713: simultaneously thicken a finite set of closed cap regions.
Overlaps of two extensions can be confined to any open neighborhood of the
original seam, even when a seam meets several other seams. -/
theorem exists_open_cap_thickenings {W ι : Type*} [TopologicalSpace W] [NormalSpace W]
    [Finite ι] (K O : ι → Set W) (seam : ι → ι → Set W)
    (hK : ∀ i, IsClosed (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hseam : ∀ i j, IsOpen (seam i j))
    (hface : ∀ i j, i ≠ j → K i ∩ K j ⊆ seam i j) :
    ∃ U : ι → Set W, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ O i) ∧
      ∀ i j, i ≠ j → U i ∩ U j ⊆ seam i j := by
  classical
  have hpair (i j : ι) :
      ∃ A B : Set W, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧
        (i ≠ j → A ∩ B ⊆ seam i j) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h hij).elim⟩
    · have hd : Disjoint (K i) (K j \ seam i j) :=
        Set.disjoint_left.mpr fun x hx hy => hy.2 (hface i j hij ⟨hx, hy.1⟩)
      obtain ⟨A, B, hA, hB, hi, hj, hAB⟩ :=
        normal_separation (hK i) ((hK j).sdiff (hseam i j)) hd
      exact ⟨A, B ∪ seam i j, hA, hB.union (hseam i j), hi,
        fun x hx => if hs : x ∈ seam i j then Or.inr hs else Or.inl (hj ⟨hx, hs⟩),
        fun _ x hx => hx.2.elim (fun hb => (Set.disjoint_left.mp hAB hx.1 hb).elim) id⟩
  choose A B hA hB hi hj hAB using hpair
  let U i := O i ∩ ⋂ j, A i j ∩ B j i
  exact ⟨U, fun i => ⟨(hO i).inter (isOpen_iInter_of_finite fun j => (hA i j).inter (hB j i)),
    fun x hx => ⟨hKO i hx, mem_iInter.mpr fun j => ⟨hi i j hx, hj j i hx⟩⟩,
    inter_subset_left⟩, fun i j hij x hx =>
      hAB i j hij ⟨(mem_iInter.mp hx.1.2 j).1, (mem_iInter.mp hx.2.2 i).2⟩⟩

section Assembly

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

namespace PastingBall

/-- F l.700–713: keep each input ball of the cut filling as one dependent entry. -/
def ofFilling (F : Filling H W o c) (i : Fin F.n) : PastingBall H o :=
  ⟨F.chart i, F.link i, F.label i, F.isBallChart i⟩

end PastingBall

namespace CollaredSheet

/-- F l.709–713: continue an actual cap cut from a common filling to an open
neighborhood of its closed region. -/
def ofFilling (F : Filling H W o c) (U : Set W) (hU : IsOpen U) :
    CollaredSheet W (⋃ i, (PastingBall.ofFilling F i).openBall) where
  domain := U
  open_domain := hU
  surface := F.surface
  framed := fun x _ => FramedAt.of_isFramedSurface F.isFramedSurface x

omit [IsManifold (𝓡 4) ∞ W] in
/-- F l.709–713: the extensions at every level of the hierarchy can be taken on
unions of leaf neighborhoods. If two unions have been pasted from a common
filling, their full germs agree throughout their overlap. -/
theorem compatible_of_agreeOn {hole : Set W} {S : SurfaceData W}
    (P Q : CollaredSheet W hole)
    (hP : AgreeOn P.surface S P.domain) (hQ : AgreeOn Q.surface S Q.domain) :
    P.Compatible Q :=
  fun x hx => ⟨(hP x hx.1).1.trans (hQ x hx.2).1.symm,
    (hP x hx.1).2.trans (hQ x hx.2).2.symm⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- F l.709–713: the union of two nodes in a cut hierarchy still reads the
original full germ, including on the common face of its children. -/
theorem paste_agreeOn {hole : Set W} {S : SurfaceData W} (P Q : CollaredSheet W hole)
    (hP : AgreeOn P.surface S P.domain) (hQ : AgreeOn Q.surface S Q.domain) :
    let h := P.compatible_of_agreeOn Q hP hQ
    AgreeOn (P.paste Q h).surface S (P.domain ∪ Q.domain) :=
  fun x hx => hx.elim
    (fun hp => let h := pasteSurface_agree_left (P.compatible_of_agreeOn Q hP hQ) x hp
      ⟨h.1.trans (hP x hp).1, h.2.trans (hP x hp).2⟩)
    (fun hq => let h := pasteSurface_agree_right (P.compatible_of_agreeOn Q hP hQ) x hq
      ⟨h.1.trans (hQ x hq).1, h.2.trans (hQ x hq).2⟩)

end CollaredSheet

variable [T2Space W] [NormalSpace W]

/-- F l.700–713: construct compatible open collar extensions for a finite
hierarchy of caps cut from one actual filling in its given ambient coordinates.
A closed input ball belongs wholly to its owner and is disjoint from the other
closed cap regions. Each overlap stays in the prescribed open seam region;
each extension keeps its own complete ball charts and avoids all other balls. -/
theorem exists_cut_cap_extensions {ι : Type*} [Finite ι] (F : Filling H W o c)
    (K : ι → Set W) (seam : ι → ι → Set W) (owner : Fin F.n → ι)
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hseam : ∀ i j, IsOpen (seam i j))
    (hface : ∀ i j, i ≠ j → K i ∩ K j ⊆ seam i j)
    (hball : ∀ b, (PastingBall.ofFilling F b).closedBall ⊆ K (owner b))
    (hclear : ∀ i b, i ≠ owner b → Disjoint (K i) (PastingBall.ofFilling F b).closedBall) :
    ∃ P : ι → CollaredSheet W (⋃ i, (PastingBall.ofFilling F i).openBall),
      (∀ i, K i ⊆ (P i).domain ∧ (P i).surface = F.surface) ∧
      (⋃ i, (P i).domain = univ) ∧
      (∀ i j, (P i).Compatible (P j)) ∧
      (∀ i j, i ≠ j → (P i).domain ∩ (P j).domain ⊆ seam i j) ∧
      (∀ b, (PastingBall.ofFilling F b).closedBall ⊆ (P (owner b)).domain ∧
        (PastingBall.ofFilling F b).CollaredBy (P (owner b)).surface) ∧
      ∀ i b, i ≠ owner b → Disjoint (P i).domain (PastingBall.ofFilling F b).closedBall := by
  let balls := PastingBall.ofFilling F
  let O i := (⋃ b : {b // i ≠ owner b}, (balls b.val).closedBall)ᶜ
  have hClosed (b : Fin F.n) : IsClosed (balls b).closedBall :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (F.isBallChart b).continuousOn).isClosed
  have hO i : IsOpen (O i) :=
    (isClosed_iUnion_of_finite fun b : {b // i ≠ owner b} => hClosed b.val).isOpen_compl
  have hKO i : K i ⊆ O i := fun x hx hx' =>
    let ⟨b, hb⟩ := mem_iUnion.mp hx'
    Set.disjoint_left.mp (hclear i b.val b.property) hx hb
  obtain ⟨U, hU, hUU⟩ := exists_open_cap_thickenings K O seam hK hO hKO hseam hface
  let P i := CollaredSheet.ofFilling F (U i) (hU i).1
  have hcoverU : ⋃ i, U i = univ :=
    eq_univ_of_subset (iUnion_mono fun i => (hU i).2.1) hcover
  exact ⟨P, fun i => ⟨(hU i).2.1, rfl⟩, hcoverU,
    fun _ _ _ _ => ⟨Iff.rfl, rfl⟩, hUU,
    fun b => ⟨(hball b).trans (hU (owner b)).2.1, F.collar b⟩,
    fun i b hib => Set.disjoint_left.mpr fun _ hx hb =>
      (hU i).2.2 hx (mem_iUnion.mpr ⟨⟨b, hib⟩, hb⟩)⟩

/-- F l.709–713: for a three-cap cut of an actual filling, construct the open
extensions required by reassociation. Each bracketing is an actual filling
with the original dependent tags and ball charts, in its own enumeration. -/
theorem exists_threeCap_reassociation_of_cut {m n : ℕ} (F : Filling H W o c)
    (K : Fin 3 → Set W) (seam : Fin 3 → Fin 3 → Set W) (owner : Fin F.n → Fin 3)
    (hK : ∀ i, IsClosed (K i)) (hcover : ⋃ i, K i = univ)
    (hseam : ∀ i j, IsOpen (seam i j))
    (hface : ∀ i j, i ≠ j → K i ∩ K j ⊆ seam i j)
    (hball : ∀ b, (PastingBall.ofFilling F b).closedBall ⊆ K (owner b))
    (hclear : ∀ i b, i ≠ owner b → Disjoint (K i) (PastingBall.ofFilling F b).closedBall)
    (e : Fin n ≃ Fin F.n) (e' : Fin m ≃ Fin F.n) :
    ∃ P : Fin 3 → CollaredSheet W (⋃ i, (PastingBall.ofFilling F i).openBall),
      (∀ i, K i ⊆ (P i).domain) ∧
      (∀ i j, i ≠ j → (P i).domain ∩ (P j).domain ⊆ seam i j) ∧
      ∃ (h01 : (P 0).Compatible (P 1)) (h02 : (P 0).Compatible (P 2))
        (h12 : (P 1).Compatible (P 2)), ∃ L R : Filling H W o c,
        L.surface = (((P 0).paste (P 1) h01).paste (P 2)
          ((P 0).paste_compatible (P 1) (P 2) h01 h02 h12)).surface ∧
        R.surface = ((P 0).paste ((P 1).paste (P 2) h12)
          ((P 0).compatible_paste (P 1) (P 2) h01 h02 h12)).surface ∧
        (∃ hn : L.n = n, ∀ i, L.tag (Fin.cast hn.symm i) = F.tag (e i) ∧
          L.chart (Fin.cast hn.symm i) = F.chart (e i)) ∧
        (∃ hm : R.n = m, ∀ i, R.tag (Fin.cast hm.symm i) = F.tag (e' i) ∧
          R.chart (Fin.cast hm.symm i) = F.chart (e' i)) ∧ L.Isotopic R := by
  obtain ⟨P, hP, hU, hcomp, hseams, hballs, -⟩ :=
    exists_cut_cap_extensions F K seam owner hK hcover hseam hface hball hclear
  have hU' : ((P 0).domain ∪ (P 1).domain) ∪ (P 2).domain = univ := by
    rw [← hU]
    ext x
    simp only [mem_union, mem_iUnion]
    exact ⟨fun h => h.elim (fun h' => h'.elim (fun hx => ⟨0, hx⟩) (fun hx => ⟨1, hx⟩))
      (fun hx => ⟨2, hx⟩), fun ⟨i, hi⟩ => by fin_cases i <;> tauto⟩
  have hballs' : ∀ b, (((PastingBall.ofFilling F b).closedBall ⊆ (P 0).domain) ∧
        (PastingBall.ofFilling F b).CollaredBy (P 0).surface) ∨
      (((PastingBall.ofFilling F b).closedBall ⊆ (P 1).domain) ∧
        (PastingBall.ofFilling F b).CollaredBy (P 1).surface) ∨
      (((PastingBall.ofFilling F b).closedBall ⊆ (P 2).domain) ∧
        (PastingBall.ofFilling F b).CollaredBy (P 2).surface) := by
    intro b
    have hb := hballs b
    generalize owner b = k at hb
    fin_cases k <;> tauto
  have hend : ∀ᶠ x in cocompact W,
      ∀ D ∈ ({P 0, P 1, P 2} : Set (CollaredSheet W _)), x ∈ D.domain →
        D.surface.f x = c.f x ∧ (x ∈ D.surface.carrier ↔ x ∈ c.carrier) :=
    F.end_eq.mono fun x hx D hD _ => by
      rcases hD with h | h | h
      · rw [h, (hP 0).2]
        exact hx
      · rw [h, (hP 1).2]
        exact hx
      · rw [h, (hP 2).2]
        exact hx
  exact ⟨P, fun i => (hP i).1, hseams, hcomp 0 1, hcomp 0 2, hcomp 1 2,
    (P 0).exists_threeCap_reassociation (PastingBall.ofFilling F) (P 1) (P 2) e e'
      (hcomp 0 1) (hcomp 0 2) (hcomp 1 2) hU' F.disjoint hballs' hend⟩

end Assembly

end ExoticS4.Movie
