/- Chain-level reduction of Hom complexes to planar matching complexes (F l.1334–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Homological.DeformationRetract

/-! # Retractions of foam Hom complexes -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

namespace Cx

universe u

variable {k : Type} {A : Type u} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]
variable {K K' L L' : Cx A}

/-- Precompose and postcompose matrices by degree-zero chain maps (F l.1347–1350). -/
def homSandwich (a : K' ⟶ K) (b : L ⟶ L') :
    GComplex.Hom (homComplex₀ (k := k) K L) (homComplex₀ K' L') where
  f := (Linear.comp K'.X L.X L'.X).flip b.f ∘ₗ Linear.comp K'.X K.X L.X a.f
  comm := by
    apply LinearMap.ext
    intro x
    change (a.f ≫ homDifferential (k := k) K L x) ≫ b.f =
      homDifferential (k := k) K' L' ((a.f ≫ x) ≫ b.f)
    rw [homDifferential_comp, homDifferential_comp,
      show homDifferential (k := k) L L' b.f = 0 from b.closed,
      show homDifferential (k := k) K' K a.f = 0 from a.closed,
      matrixSign_of_homog b.deg]
    simp
  deg_le h q f hf := by
    change f ∈ homBideg (k := k) K L h q at hf
    change (a.f ≫ f) ≫ b.f ∈ homBideg (k := k) K' L' h q
    by_cases hq : q = 0
    · simp only [homBideg, hq, ite_true] at hf ⊢
      exact ((a.deg.comp hf).comp b.deg).of_eq (by omega)
    · simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hf ⊢
      simp [hf]

/-- A homotopy retraction onto homological degree zero retracts strictly on the
model side, since every degree −1 endomorphism there is zero (F l.1347–1350). -/
theorem inv_hom_eq_id_of_deg_zero (e : HEquiv K K') (hK' : ∀ i, K'.deg i = 0) :
    e.inv ≫ e.hom = 𝟙 K' := by
  obtain ⟨H⟩ := e.inv_hom
  have hzero : H.h = 0 := by
    ext i j
    by_contra h
    simpa [hK'] using H.deg i j h
  exact Hom.ext (by simpa [hzero] using H.eq)

/-- A split endpoint cancellation stays split after an additive functor, including
quantum shift and foam reduction (F l.1197–1200, 1348–1350). -/
theorem HEquiv.map_split {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {U V : Cx A} (e : Cx.HEquiv U V) (he : e.inv ≫ e.hom = 𝟙 V) :
    (e.map F).inv ≫ (e.map F).hom = 𝟙 _ :=
  ((Cx.map F).map_comp e.inv e.hom).symm.trans
    ((congrArg (Cx.map F).map he).trans ((Cx.map F).map_id V))

/-- The Hom contraction for split endpoint cancellations, including when the retained
exterior has a differential (F l.1347–1350, 2572–2574). -/
def homDeformationRetractOfSplit (e : HEquiv K K') (f : HEquiv L L')
    (hK : e.inv ≫ e.hom = 𝟙 K') (hL : f.inv ≫ f.hom = 𝟙 L') :
    GComplex.DeformationRetract (homComplex₀ (k := k) K L) (homComplex₀ K' L') := by
  let H := Classical.choice e.hom_inv
  let J := Classical.choice f.hom_inv
  -- Use the negatives of the object homotopies, which contract id minus the composite.
  refine
    { project := homSandwich e.inv f.hom
      embed := homSandwich e.hom f.inv
      homotopy := -(Linear.comp K.X L.X L.X).flip J.h -
        (((Linear.comp K.X L.X L.X).flip (f.hom ≫ f.inv).f).comp
          ((Linear.comp K.X K.X L.X H.h).comp (matrixSign K L)))
      homotopy_deg := ?_
      project_include := ?_
      contract := ?_ }
  · intro h q x hx
    change x ∈ homBideg (k := k) K L h q at hx
    change -(x ≫ J.h) - ((H.h ≫ matrixSign (k := k) K L x) ≫ (f.hom ≫ f.inv).f) ∈
      homBideg (k := k) K L (h - 1) q
    by_cases hq : q = 0
    · simp only [homBideg, hq, ite_true] at hx ⊢
      have hx' : IsHomog K.deg L.deg h (matrixSign (k := k) K L x) := by
        rw [matrixSign_of_homog hx]
        exact zsmul_mem (show x ∈ homPart (k := k) K L h from hx) _
      exact ((hx.comp J.deg).neg.sub
        (((H.deg.comp hx').comp (f.hom ≫ f.inv).deg).of_eq (by omega))).of_eq (by omega)
    · simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hx ⊢
      simp [hx]
  · intro x
    change (e.inv.f ≫ ((e.hom.f ≫ x) ≫ f.inv.f)) ≫ f.hom.f = x
    have he := congrArg Hom.f hK
    have hf := congrArg Hom.f hL
    simp only [comp_f, id_f] at he hf
    calc
      _ = (e.inv.f ≫ e.hom.f) ≫ x ≫ (f.inv.f ≫ f.hom.f) := by
        simp only [Category.assoc]
      _ = x := by rw [he, hf, Category.id_comp, Category.comp_id]
  · intro x
    change K.X ⟶ L.X at x
    let E := (e.hom ≫ e.inv).f
    let F := (f.hom ≫ f.inv).f
    let d := homDifferential (k := k) K L
    let s := matrixSign (k := k) K L
    change d (-(x ≫ J.h) - (H.h ≫ s x) ≫ F) + (-(d x ≫ J.h) - (H.h ≫ s (d x)) ≫ F) =
      x - (e.hom.f ≫ ((e.inv.f ≫ x) ≫ f.hom.f)) ≫ f.inv.f
    have hE : homDifferential (k := k) K K H.h = E - 𝟙 K.X := by
      rw [homDifferential_apply, matrixSign_of_homog H.deg]
      norm_num
      rw [show E = K.d ≫ H.h + H.h ≫ K.d + 𝟙 K.X from H.eq]
      abel
    have hF : homDifferential (k := k) L L J.h = F - 𝟙 L.X := by
      rw [homDifferential_apply, matrixSign_of_homog J.deg]
      norm_num
      rw [show F = L.d ≫ J.h + J.h ≫ L.d + 𝟙 L.X from J.eq]
      abel
    have hf : homDifferential (k := k) L L F = 0 := (f.hom ≫ f.inv).closed
    have sf : matrixSign (k := k) L L F = F := by
      rw [matrixSign_of_homog (show IsHomog L.deg L.deg 0 F from (f.hom ≫ f.inv).deg)]
      simp
    have sj : matrixSign (k := k) L L J.h = -J.h := by
      rw [matrixSign_of_homog J.deg]
      norm_num
    have ds : ∀ x, d (s x) = -s (d x) := (homComplex₀ (k := k) K L).d_sgn
    change ∀ x, homDifferential (k := k) K L (matrixSign (k := k) K L x) =
      -matrixSign (k := k) K L (homDifferential (k := k) K L x) at ds
    rw [show (e.hom.f ≫ ((e.inv.f ≫ x) ≫ f.hom.f)) ≫ f.inv.f = E ≫ x ≫ F by
      simp only [E, F, comp_f, Category.assoc]]
    dsimp only [d, s]
    simp only [map_sub, map_neg, homDifferential_comp, hE, hF, hf, matrixSign_comp, sf, sj, ds,
      matrixSign_sq, Limits.comp_zero, zero_add, Preadditive.neg_comp, Preadditive.comp_neg,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      Category.assoc]
    abel

/-- Concentration of the models makes their endpoint cancellations split
strictly (F l.1347–1350). -/
def homDeformationRetract (e : HEquiv K K') (f : HEquiv L L')
    (hK : ∀ i, K'.deg i = 0) (hL : ∀ j, L'.deg j = 0) :
    GComplex.DeformationRetract (homComplex₀ (k := k) K L) (homComplex₀ K' L') :=
  homDeformationRetractOfSplit e f (inv_hom_eq_id_of_deg_zero e hK) (inv_hom_eq_id_of_deg_zero f hL)

/-- If every term of the source and target has homological degree zero, their
matrix Hom has no chains off degree zero (F l.1191–1195). -/
theorem homComplex₀_deg_eq_bot (hK : ∀ i, K.deg i = 0) (hL : ∀ j, L.deg j = 0)
    {h q : ℤ} (hh : h ≠ 0) : (homComplex₀ (k := k) K L).deg h q = ⊥ := by
  change homBideg (k := k) K L h q = ⊥
  by_cases hq : q = 0
  · simp only [homBideg, hq, ite_true]
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot k).2
    ext i j
    by_contra h
    exact hh (by simpa [hK, hL, eq_comm] using hx i j h)
  · simp [homBideg, hq]

end Cx

section Quantum

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
variable {E : Type} {P : Pigments R}

open Classical in
/-- The sum of a family of bigraded retractions is a bigraded retraction (F l.1337). -/
def _root_.ExoticS4.GComplex.DeformationRetract.sum {I : Type} {A B : I → GComplex k}
    (r : ∀ i, GComplex.DeformationRetract (A i) (B i)) :
    GComplex.DeformationRetract (GComplex.sum I A) (GComplex.sum I B) where
  project := GComplex.Hom.sumFamily fun i => (r i).project
  embed := GComplex.Hom.sumFamily fun i => (r i).embed
  homotopy := DirectSum.lmap fun i => (r i).homotopy
  homotopy_deg := fun {h q x} hx => GComplex.sum_deg_le
    (S := ((GComplex.sum I A).deg (h - 1) q).comap (DirectSum.lmap fun i => (r i).homotopy))
    (fun i y hy => by
      let H : (GComplex.sum I A).V →ₗ[k] (GComplex.sum I A).V :=
        DirectSum.lmap fun i => (r i).homotopy
      have hi : H (GComplex.sumIncl A i y) = GComplex.sumIncl A i ((r i).homotopy y) :=
        DirectSum.lmap_lof (fun i => (r i).homotopy) i y
      change H (GComplex.sumIncl A i y) ∈ (GComplex.sum I A).deg (h - 1) q
      rw [hi]
      exact GComplex.sumIncl_mem A i ((r i).homotopy_deg hy)) hx
  project_include := by
    intro x
    change DirectSum.lmap (fun i => (r i).project.f)
      (DirectSum.lmap (fun i => (r i).embed.f) x) = x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      simp only [DirectSum.lmap_of, (r i).project_include]
    | add x y hx hy => simp only [map_add, hx, hy]
  contract := by
    intro x
    change DirectSum I (fun i => (A i).V) at x
    change DirectSum.lmap (fun i => (A i).d) (DirectSum.lmap (fun i => (r i).homotopy) x) +
      DirectSum.lmap (fun i => (r i).homotopy) (DirectSum.lmap (fun i => (A i).d) x) =
      x - DirectSum.lmap (fun i => (r i).embed.f) (DirectSum.lmap (fun i => (r i).project.f) x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      simp only [DirectSum.lmap_of, ← map_add, ← map_sub, (r i).contract]
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy]
      abel

private theorem sum_deg_eq_bot {I : Type} {A : I → GComplex k} {h q : ℤ}
    (hA : ∀ i, (A i).deg h q = ⊥) : (GComplex.sum I A).deg h q = ⊥ :=
  eq_bot_iff.mpr (GComplex.sum_deg_le fun i x hx => by
    rw [hA i, Submodule.mem_bot] at hx
    simp [hx])

namespace FoamCat

variable {K L M N : Cx (FoamCat P k E)}

/-- The retraction on the actual all-quantum equivariant foam Hom (F l.1347–1350). -/
def homDeformationRetract (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    GComplex.DeformationRetract (homComplex K L) (homComplex M N) :=
  GComplex.DeformationRetract.sum fun q =>
    (Cx.homDeformationRetract e (f.map (shiftFunctor P k E q)) hM hN).qshift q

/-- The Hom of degree-zero planar models is supported in degree zero in all quantum
degrees (F l.1191–1195, 1337). -/
theorem hom_deg_eq_bot (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0)
    {h q : ℤ} (hh : h ≠ 0) : (homComplex M N).deg h q = ⊥ :=
  sum_deg_eq_bot fun j =>
    Cx.homComplex₀_deg_eq_bot (L := (shiftCx j).obj N) hM hN (q := q - j) hh

namespace Reduced

/-- The same construction on the actual reduced foam Hom, after specializing the object
homotopy equivalences (F l.1197–1200, 1383). -/
def homDeformationRetract (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    GComplex.DeformationRetract (homComplex K L) (homComplex M N) :=
  GComplex.DeformationRetract.sum fun q =>
    (Cx.homDeformationRetract (e.map (FoamCat₀.reduce P k E))
      ((f.map (FoamCat₀.reduce P k E)).map (FoamCat₀.shiftFunctor P k E q)) hM hN).qshift q

/-- Reduced Homs between degree-zero models are supported in degree zero
(F l.1191–1200, 1337). -/
theorem hom_deg_eq_bot (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0)
    {h q : ℤ} (hh : h ≠ 0) : (homComplex M N).deg h q = ⊥ :=
  sum_deg_eq_bot fun j =>
    Cx.homComplex₀_deg_eq_bot (K := FoamCat₀.reduceCx.obj M)
      (L := (FoamCat₀.shiftCx j).obj (FoamCat₀.reduceCx.obj N)) hM hN (q := q - j) hh

end Reduced
end FoamCat
end Quantum

namespace MatchingModel

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
variable {E : Type} [Fintype E] [DecidableEq E] {P : Pigments R}

/-- The reduced foam Hom retracts onto the existing quantum-graded arc Hom whenever
its endpoints have been reduced to the indicated matching generators
(F l.1201–1212, 1334–1350). -/
def homDeformationRetract (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) :
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex K L) (Arc₀.homComplex hT a b) := by
  let r := FoamCat.Reduced.homDeformationRetract e f (fun _ => rfl) (fun _ => rfl)
  refine
    { project := (homMap P hT a b).comp r.project
      embed := r.embed.comp (homInv P hT a b)
      homotopy := r.homotopy
      homotopy_deg := r.homotopy_deg
      project_include := ?_
      contract := ?_ }
  · intro x
    change (homMap P hT a b).f (r.project.f (r.embed.f ((homInv P hT a b).f x))) = x
    rw [r.project_include, homMap_homInv]
  · intro x
    change _ = x - r.embed.f ((homInv P hT a b).f ((homMap P hT a b).f (r.project.f x)))
    rw [homInv_homMap]
    exact r.contract x

end MatchingModel
end ExoticS4.Gl2.Tangle
