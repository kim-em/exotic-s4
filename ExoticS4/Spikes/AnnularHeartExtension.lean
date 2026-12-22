module

public import ExoticS4.Lib.Annular.IdentitySector
public import ExoticS4.Lib.Homological.Hochschild.TensorCoordinates
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The first extension class on the positive core

In the ordinary two-foot meridional cut, the identity with a single suspended dot
has bidegree `(-1,2)`. It survives in the normalized complex of actual matching
arrows. X 3934–3953, 3982–3996, 4202–4222, 4294–4301, 4447–4453.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.AnnularHeartExtension

open Gl2 Hochschild

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching 1)

local notation "D" => Gl2.Annular.matchingDisk hT r
local notation "A" => Matching.toArc P k r r

/-- The single dotted component contains even foot zero. -/
def mark : Finset (Quotient (Equiv.Perm.SameCycle.setoid ((A).perm⁻¹ * (A).perm))) :=
  {Quotient.mk _ (⟨0, by decide⟩ : Matching.Evens 1)}

/-- The disk matching with its unique component dotted (X 3992–3996). -/
def dot : Arrow D r r where
  weight := 2
  val := Arc₀.dotted₀ hT A A (mark (P := P) (k := k) r)
  homogeneous := by
    change _ ∈ Arc₀.homDeg hT A A 2
    exact Submodule.subset_span ⟨⟨_, by
      simp [Arc₀.degree, Matching.card_evens r, Matching.circles_toArc,
        Matching.circleCount_self]⟩, rfl⟩

/-- The cyclic coefficient is the identity and the sole reduced letter is the dot. -/
def barredDot : Word D :=
  cyclic D (identityArrow D r) (.cons (dot hT r) (Nat.zero_lt_succ 1) (Path.nil (C := D) r))

/-- The Hochschild boundary is the difference of the two ways of composing with the
identity, with the same base matching on each face (X 3982–3996). -/
theorem barredDot_closed : (complex D).d (tensor D (barredDot hT r)) = 0 := by
  have he : (identityArrow D r).comp (dot hT r) = (dot hT r).comp (identityArrow D r) :=
    Arrow.ext rfl (((D).compL_id r r _).trans ((D).id_compL r r _).symm)
  have hb := boundary_one (identityArrow D r) (dot hT r) (Nat.zero_lt_succ 1)
  rw [he, sub_self] at hb
  exact (boundary_tensor _).trans ((congrArg (relations D).mkQ hb).trans (map_zero _))

private theorem matching_eq (a b : Matching 1) : a = b := by
  have he : a.σ = b.σ := Equiv.ext fun i => by
    have := a.noFix i
    have := b.noFix i
    omega
  cases a
  cases b
  cases he
  rfl

private theorem weight_one_zero {a b : Matching 1} (f : Arrow D a b) (hf : f.weight = 1) :
    f.val = 0 := by
  obtain rfl := matching_eq a b
  have hm := f.homogeneous
  rw [hf] at hm
  change f.val ∈ Arc₀.homDeg hT _ _ 1 at hm
  have hz : Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r a) 1 = ⊥ := by
    rw [← Submodule.finrank_eq_zero, Matching.finrank_homDeg_toArc, Matching.circleCount_self]
    decide
  exact (Submodule.mem_bot k).1 (hz ▸ hm)

/-- A length-two primitive of weight two would have a weight-one first letter,
which vanishes on the two-foot disk (X 4001–4007, 4447–4453). -/
theorem no_primitive_degree : degree D (-2) 2 = ⊥ := by
  refine le_antisymm (degree_le ?_) bot_le
  rintro ⟨a, b, g, p⟩ hw
  have hl : -(p.length : ℤ) = -2 := congrArg Prod.fst hw
  have hq : ((g.weight + p.weight : ℕ) : ℤ) = 2 := congrArg Prod.snd hw
  cases p with
  | nil => simp [Hochschild.Path.length] at hl
  | cons f hf p =>
    have hp := p.length_le_weight
    simp only [Hochschild.Path.length] at hl
    simp only [Path.weight] at hq
    have hf0 := weight_one_zero hT r f (by omega)
    have he : f.smul 0 = f := Arrow.ext rfl ((zero_smul k f.val).trans hf0.symm)
    have ht := tensor_bar_smul D 0 g (Path.nil (C := D) a) f hf p
    simpa only [barSlot, Path.append, he, zero_smul, Submodule.mem_bot, cyclic] using ht

/-- The barred dot gives an actual homogeneous cohomology class of the ordinary
two-foot cut, before any geometric Hom comparison (X 3982–3996). -/
def extensionClass : (complex D).Hdeg (-1) 2 :=
  ⟨_, (complex D).cls_mem_Hdeg (barredDot_closed hT r) (tensor_mem_degree (barredDot hT r))⟩

theorem extensionClass_ne_zero : extensionClass hT r ≠ 0 := by
  intro hz
  have hc := congrArg Subtype.val hz
  obtain ⟨y, hy⟩ := ((complex D).cls_eq_zero_iff_exists _ _).1 hc
  obtain ⟨z, hzdeg, hd⟩ := (complex D).exists_primitive_of_mem_deg
    (h := -1) (q := 2) (tensor_mem_degree (barredDot hT r)) y hy
  have hz0 : z = 0 := (Submodule.mem_bot k).1 (no_primitive_degree hT r ▸ hzdeg)
  have hid : (D).id r ≠ 0 := fun h =>
    one_ne_zero ((Gl2.Annular.undottedCoordinate_identity hT r r).symm.trans
      ((congrArg (Gl2.Annular.undottedCoordinate hT r r) h).trans (map_zero _)))
  have hdot : (dot hT r).val ≠ 0 := by
    change Arc₀.dotted₀ hT A A _ ≠ 0
    simpa only [Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
      (Arc₀.dotted₀Basis hT A A).ne_zero (mark (P := P) (k := k) r)
  have ht : tensor D (barredDot hT r) = 0 := hd.symm.trans (by rw [hz0, map_zero]; rfl)
  exact tensor_ne_zero (barredDot hT r) hid ⟨hdot, trivial⟩ ht

/-- Image of the class in the quotient by degenerate matching words. -/
def normalizedClass : (Gl2.Annular.normalizedComplex hT r).Hdeg (-1) 2 :=
  ⟨_, (Gl2.Annular.normalizedInsert hT r).mapH_mem_Hdeg (extensionClass hT r).property⟩

theorem normalizedClass_ne_zero : normalizedClass hT r ≠ 0 := by
  intro hz
  let i := Gl2.Annular.normalizedInsert hT r
  let p := Gl2.Annular.normalizedProject hT r
  have hcomp : ∀ x, (p.comp i).f x = (GComplex.Hom.id _).f x :=
    LinearMap.congr_fun (Unreduced.relativeProject_insert D)
  apply extensionClass_ne_zero hT r
  apply Subtype.ext
  change (extensionClass hT r).val = 0
  have eqn := (GComplex.Hom.mapH_congr hcomp (extensionClass hT r).val)
  replace eqn := (GComplex.Hom.mapH_comp p i (extensionClass hT r).val).symm.trans
    (eqn.trans (GComplex.Hom.mapH_id _ _))
  change p.mapH (normalizedClass hT r).val = _ at eqn
  rw [hz] at eqn
  exact eqn.symm.trans p.mapH.map_zero

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Given the ordinary two-foot cut identification for the shifted labels, realize the
barred dot as a connecting arrow. The middle term cannot split over the quotient.
This construction uses no heart or reconstruction (X 3982–3996, 4214–4222). -/
theorem exists_nonsplit_extension {S B : C}
    (cut : (Gl2.Annular.normalizedComplex hT r).Hdeg (-1) 2 ≃+ (S ⟶ B⟦(1 : ℤ)⟧)) :
    ∃ (E : C) (i : B ⟶ E) (p : E ⟶ S),
      Triangle.mk i p (cut (normalizedClass hT r)) ∈ distTriang C ∧
      (¬ ∃ s : S ⟶ E, s ≫ p = 𝟙 S) ∧
      ∀ t : Triangulated.TStructure C, t.heart B → t.heart S → t.heart E := by
  let e := cut (normalizedClass hT r)
  obtain ⟨E, i, p, hTrian⟩ := distinguished_cocone_triangle₂ e
  refine ⟨E, i, p, hTrian, ?_, fun t hB hS => (t.mem_heart_iff E).2 ?_⟩
  swap
  · obtain ⟨b₁, b₂⟩ := (t.mem_heart_iff B).1 hB
    obtain ⟨s₁, s₂⟩ := (t.mem_heart_iff S).1 hS
    exact ⟨t.isLE₂ _ hTrian 0 b₁ s₁, t.isGE₂ _ hTrian 0 b₂ s₂⟩
  rintro ⟨s, hs⟩
  have hpe : p ≫ e = 0 := comp_distTriang_mor_zero₂₃ _ hTrian
  exact normalizedClass_ne_zero hT r (cut.map_eq_zero_iff.mp (show e = 0 from calc
    e = (s ≫ p) ≫ e := by rw [hs, Category.id_comp]
    _ = 0 := by rw [Category.assoc, hpe, comp_zero]))

variable {C' : Type*} [Category* C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']

/-- If the stable augmentation kills the positive-weight class, it sends both named
arrows of its extension triangle to the biproduct inclusion and projection
(X 3934–3938, 4294–4301). -/
theorem augmented_maps {S B E : C}
    (cut : (Gl2.Annular.normalizedComplex hT r).Hdeg (-1) 2 ≃+ (S ⟶ B⟦(1 : ℤ)⟧))
    (i : B ⟶ E) (p : E ⟶ S)
    (h : Triangle.mk i p (cut (normalizedClass hT r)) ∈ distTriang C)
    (F : C ⥤ C') [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.map (cut (normalizedClass hT r)) = 0) :
    ∃ e : F.obj E ≅ F.obj B ⊞ F.obj S,
      F.map i ≫ e.hom = biprod.inl ∧ F.map p = e.hom ≫ biprod.snd :=
  exists_iso_binaryBiproduct_of_distTriang _ (F.map_distinguished _ h)
    (by dsimp; rw [hF, zero_comp])

end ExoticS4.Spikes.AnnularHeartExtension
