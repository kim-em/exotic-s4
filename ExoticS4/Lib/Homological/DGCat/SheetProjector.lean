module

public import ExoticS4.Lib.Homological.Survival
public import ExoticS4.Lib.Homological.DGCat.BarBalance

/-!
# Identifying the binary sheet projector on cohomology

The two factor maps in X l.8081–8087 identify the sign projectors on the Homs
and on both endpoint modules, once they read the normalized volume as the
corresponding sign. This is the one-color interface used by the page proof.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

/-- A bilinear identity between the chain maps induces the corresponding
identity for the cohomology operations. -/
theorem Hom.mapH₂_natural {k : Type} [CommRing k] {A B D A' B' D' : GComplex k}
    (μ : Hom (A.tensor B) D) (μ' : Hom (A'.tensor B') D')
    (f : Hom A A') (g : Hom B B') (h : Hom D D')
    (hn : ∀ x y, h.f (μ.f (x ⊗ₜ[k] y)) = μ'.f (f.f x ⊗ₜ[k] g.f y))
    (x : A.H) (y : B.H) :
    h.mapH (μ.mapH₂ x y) = μ'.mapH₂ (f.mapH x) (g.mapH y) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls x
  obtain ⟨y, hy, rfl⟩ := exists_cls y
  simp only [Hom.mapH_cls, Hom.mapH₂_cls]
  exact D'.cls_eq_of_sub_eq_d _ _ 0 (by rw [hn, sub_self, map_zero])

private theorem Hom.mapH₂_left_unit {k : Type} [CommRing k] {A B : GComplex k}
    (μ : Hom (A.tensor B) B) {e : A.V} (he : A.d e = 0)
    (h : ∀ x, μ.f (e ⊗ₜ[k] x) = x) (x : B.H) :
    μ.mapH₂ (A.cls e he) x = x := by
  obtain ⟨x, hx, rfl⟩ := exists_cls x
  rw [μ.mapH₂_cls]
  exact B.cls_eq_of_sub_eq_d _ _ 0 (by rw [h, sub_self, map_zero])

private theorem Hom.mapH₂_right_unit {k : Type} [CommRing k] {A B : GComplex k}
    (μ : Hom (A.tensor B) A) {e : B.V} (he : B.d e = 0)
    (h : ∀ x, μ.f (x ⊗ₜ[k] e) = x) (x : A.H) :
    μ.mapH₂ x (B.cls e he) = x := by
  obtain ⟨x, hx, rfl⟩ := exists_cls x
  rw [μ.mapH₂_cls]
  exact A.cls_eq_of_sub_eq_d _ _ 0 (by rw [h, sub_self, map_zero])

end GComplex

namespace DGCat

open GComplex

variable {k : Type} [Field k]

/-- The linear action of the binary sheet class `(1 + χu)/2` (X l.8081). -/
noncomputable def sheetProjector {V : Type} [AddCommGroup V] [Module k V]
    (u : Module.End k V) (χ : Bool) : Module.End k V :=
  (2 : k)⁻¹ • (1 + if χ then u else -u)

theorem sheetProjector_coordinate {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (h₂ : (2 : k) ≠ 0)
    (u : Module.End k V) (f : V →ₗ[k] W) (χ τ : Bool)
    (h : ∀ x, f (u x) = (if τ then (1 : k) else -1) • f x) (x : V) :
    f (sheetProjector u χ x) = if χ = τ then f x else 0 := by
  cases χ <;> cases τ <;>
    simp [sheetProjector, h, ← two_smul k, smul_smul, mul_inv_cancel₀ h₂]

open Classical in
/-- The product in X l.8080–8086 acts by the test for agreement of the
whole sign tuple on any coordinate where the normalized volumes are read
as their prescribed signs. The formula works in the given order, and when
the sheet actions commute it is independent of that order. -/
theorem sheetProjector_product_coordinate {I V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (h₂ : (2 : k) ≠ 0)
    (u : I → Module.End k V) (f : V →ₗ[k] W) (χ τ : I → Bool)
    (h : ∀ j x, f (u j x) = (if τ j then (1 : k) else -1) • f x)
    (indices : List I) (x : V) :
    f ((indices.map (fun j => sheetProjector (u j) (χ j))).prod x) =
      if ∀ j ∈ indices, χ j = τ j then f x else 0 := by
  induction indices with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, sheetProjector_coordinate h₂
      (u j) f (χ j) (τ j) (h j)]
    by_cases hj : χ j = τ j <;> simp [hj, ih]

/-- An intertwining jointly injective pair identifies the kernel of either
factor map with the kernel of the corresponding sheet action (X l.8081–8086). -/
theorem sheetProjector_eq_zero_iff {V : Type} [AddCommGroup V] [Module k V]
    (h₂ : (2 : k) ≠ 0) (u : Module.End k V)
    {W' : Bool → Type} [∀ χ, AddCommGroup (W' χ)] [∀ χ, Module k (W' χ)]
    (f : ∀ χ, V →ₗ[k] W' χ) (hf : Function.Injective fun x => (f true x, f false x))
    (h : ∀ τ x, f τ (u x) = (if τ then (1 : k) else -1) • f τ x) (χ : Bool) (x : V) :
    sheetProjector u χ x = 0 ↔ f χ x = 0 := by
  constructor
  · intro hz
    simpa [hz] using (sheetProjector_coordinate h₂ u (f χ) χ χ (h χ) x).symm
  · intro hz
    have hzero (τ : Bool) : f τ (sheetProjector u χ x) = f τ 0 := by
      rw [map_zero, sheetProjector_coordinate h₂ u (f τ) χ τ (h τ) x]
      split
      · rename_i he
        exact he ▸ hz
      · rfl
    exact hf (Prod.ext (hzero true) (hzero false))

variable {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}

namespace SectorSplitting

/-- Reading the normalized volume as the corresponding sign on the two
projected endomorphism complexes (X l.8050–8066, 8081–8086). -/
def ReadsVolume (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) : Prop :=
  ∀ χ a, let F := S.proj χ
    let b := F.obj a
    (F.map a a).mapH (u a) =
      (if χ then (1 : k) else -1) • ((S.alg χ).Hom b b).cls
        ((S.alg χ).id b) ((S.alg χ).id_closed b)

variable (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H)
variable (hu : S.ReadsVolume u) (h₂ : (2 : k) ≠ 0)

include hu h₂

/-- On Homs, projection to a sector has the kernel of multiplication by
the sheet projector at the target (X l.8081–8086). -/
theorem hom_projector_eq_zero_iff (χ : Bool) (a b : R.Obj) (x : (R.Hom a b).H) :
    sheetProjector ((R.comp a b b).mapH₂ (u b)) χ x = 0 ↔
      ((S.proj χ).map a b).mapH x = 0 := by
  apply sheetProjector_eq_zero_iff h₂ _ (fun τ => ((S.proj τ).map a b).mapH)
    (S.alg_split a b).1
  intro τ y
  let F := S.proj τ
  rw [Hom.mapH₂_natural _ _ (F.map b b) (F.map a b) (F.map a b)
    (fun g f => F.map_comp a b b f g), hu τ b]
  simp only [map_smul, LinearMap.smul_apply]
  congr 1
  exact Hom.mapH₂_left_unit _ _ ((S.alg τ).id_comp (F.obj a) (F.obj b)) _

/-- On the right endpoint module, projection is the action of the same
sheet projector from the right (X l.8081–8086). -/
theorem right_projector_eq_zero_iff (χ : Bool) (a : R.Obj) (x : (M.obj a).H) :
    sheetProjector ((M.act a a).mapH₂.flip (u a)) χ x = 0 ↔
      ((S.toRight χ).app a).mapH x = 0 := by
  apply sheetProjector_eq_zero_iff h₂ _ (fun τ => ((S.toRight τ).app a).mapH)
    (S.right_split a).1
  intro τ y
  let F := S.proj τ
  let f := (S.toRight τ).app a
  rw [LinearMap.flip_apply, Hom.mapH₂_natural _ _ f (F.map a a) f
    (fun z g => (S.toRight τ).app_actR a a g z), hu τ a]
  simp only [map_smul]
  congr 1
  exact Hom.mapH₂_right_unit _ _ ((S.right τ).act_id (F.obj a)) _

/-- On the left endpoint module, projection is the action of the same
sheet projector from the left (X l.8081–8086). -/
theorem left_projector_eq_zero_iff (χ : Bool) (a : R.Obj) (x : (L.obj a).H) :
    sheetProjector ((L.act a a).mapH₂ (u a)) χ x = 0 ↔
      ((S.toLeft χ).app a).mapH x = 0 := by
  apply sheetProjector_eq_zero_iff h₂ _ (fun τ => ((S.toLeft τ).app a).mapH)
    (S.left_split a).1
  intro τ y
  let F := S.proj τ
  let f := (S.toLeft τ).app a
  rw [Hom.mapH₂_natural _ _ (F.map a a) f f
    (fun g z => (S.toLeft τ).app_actL a a g z), hu τ a]
  simp only [map_smul, LinearMap.smul_apply]
  congr 1
  exact Hom.mapH₂_left_unit _ _ ((S.left τ).id_act (F.obj a)) _

end SectorSplitting

end DGCat
end ExoticS4
