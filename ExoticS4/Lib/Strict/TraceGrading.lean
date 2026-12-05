/-
The total bigrading of normalized strict traces, Route S K.9.
F l.205-217; X l.253-256, 5860-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceInternal
public import ExoticS4.Lib.Homological.Quotient
public import ExoticS4.Lib.Homological.GComplexTransport

/-!
# Total grading of strict normalized cyclic tensors

Each reduced bar letter is shifted by homological degree `-1`, and the cyclic
coefficient is not shifted. The quantum degree is the sum of all quantum degrees.
These constructions retain every dg degree and impose no positivity hypothesis.
The complex here contains the internal differential; cyclic faces are separate.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Strict.Trace
open TensorProduct DirectSum
variable {k : Type} [CommRing k] (C : DGCat k)

/-- Scalar identities form a homogeneous subcomplex of the actual Hom complex. -/
def identitiesSubcomplex (a b : C.Obj) : (C.Hom a b).Subcomplex where
  carrier := identities C a b
  sgn_mem x hx := (show (C.Hom a b).sgn x = x from
    identities_le_fixed C a b hx).symm ▸ hx
  d_mem x hx := (identities_le_ker_d C a b hx).symm ▸ zero_mem _
  proj_mem p := by
    refine fun x hx => (Submodule.span_le.2 ?_ : identities C a b ≤
      (identities C a b).comap ((C.Hom a b).proj p)) hx
    rintro _ ⟨rfl, rfl⟩
    change (C.Hom a a).proj p (C.id a) ∈ identities C a a
    by_cases hp : p = (0, 0)
    · exact hp ▸ ((C.Hom a a).proj_of_mem (0, 0) (C.id_deg a)).symm ▸
        Submodule.subset_span ⟨rfl, rfl⟩
    · exact ((C.Hom a a).proj_of_mem_ne (Ne.symm hp) (C.id_deg a)).symm ▸ zero_mem _

/-- An unsuspended reduced bar letter, with its actual quotient bigrading. -/
def reducedComplex (a b : C.Obj) : GComplex k :=
  (identitiesSubcomplex C a b).quotient

/-- Reduction is a degree-preserving chain map before suspension. -/
def reduceHom (a b : C.Obj) : GComplex.Hom (C.Hom a b) (reducedComplex C a b) :=
  (identitiesSubcomplex C a b).quotientMap

variable {C} (P : Bimodule C C)

/-- The internal complex of a normalized tail. Each bar slot is suspended once. -/
def tailComplex (a : C.Obj) : ℕ → C.Obj → GComplex k
  | 0, c => P.obj a c
  | n + 1, c => GComplex.sum C.Obj fun b =>
      ((reducedComplex C b c).shift).tensor (tailComplex a n b)

/-- The recursive graded construction has exactly the previously constructed tail module. -/
def tailEquiv (a : C.Obj) : (n : ℕ) → (c : C.Obj) →
    (tailComplex P a n c).V ≃ₗ[k] Tail P a n c
  | 0, c => LinearEquiv.refl k (P.obj a c).V
  | n + 1, c => DirectSum.congrLinearEquiv fun b =>
      TensorProduct.congr (LinearEquiv.refl k (Reduced C b c)) (tailEquiv a n b)

/-- The internal complex on a specified normalized tail module. -/
def normalizedTail (a : C.Obj) (n : ℕ) (c : C.Obj) : GComplex k :=
  (tailComplex P a n c).transport (tailEquiv P a n c)

/-- The internal complex of the length-`n` cyclic layer. -/
def layerComplex (n : ℕ) : GComplex k :=
  GComplex.sum C.Obj fun a => normalizedTail P a n a

/-- The internal complex on the existing normalized `Chains` module.
This is not the total Hochschild complex until the cyclic boundary is added. -/
def internalComplex : GComplex k := GComplex.sum ℕ (layerComplex P)

/-- The total bigrading on normalized cyclic tensors. -/
def degree (h q : ℤ) : Submodule k (Chains P) := (internalComplex P).deg h q

/-- The total bigrading is an internal direct sum, over any commutative ring. -/
theorem degree_isInternal : DirectSum.IsInternal
    (fun p : ℤ × ℤ => degree P p.1 p.2) := (internalComplex P).isInternal

set_option backward.isDefEq.respectTransparency false in
/-- The recursive equivalence respects the previously defined internal differential. -/
theorem tailEquiv_d (a : C.Obj) (n : ℕ) (c : C.Obj) :
    (tailEquiv P a n c).toLinearMap ∘ₗ (tailComplex P a n c).d =
      tailD P a n c ∘ₗ (tailEquiv P a n c).toLinearMap := by
  classical
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change
      (DirectSum.lmap fun b => TensorProduct.map
        (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
        (tailEquiv P a n b).toLinearMap) ∘ₗ
        (DirectSum.lmap fun b => tensorInternal (-reducedD C b c)
          (-reducedParity C b c) (tailComplex P a n b).d) =
      (DirectSum.lmap fun b => tensorInternal (-reducedD C b c)
        (-reducedParity C b c) (tailD P a n b)) ∘ₗ
        (DirectSum.lmap fun b => TensorProduct.map
          (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
          (tailEquiv P a n b).toLinearMap)
    rw [← DirectSum.lmap_comp, ← DirectSum.lmap_comp]
    congr 1
    funext b
    exact TensorProduct.ext' fun x y => by
      simpa [tensorInternal, LinearMap.comp_apply] using
        congrArg (fun z => (-reducedD C b c) x ⊗ₜ[k] (tailEquiv P a n b) y +
          (-reducedParity C b c) x ⊗ₜ[k] z) (LinearMap.congr_fun (ih b) y)

/-- The internal differential on the specified tail is precisely `tailD`. -/
theorem normalizedTail_d (a : C.Obj) (n : ℕ) (c : C.Obj) :
    (normalizedTail P a n c).d = tailD P a n c :=
  LinearMap.ext fun x =>
    (LinearMap.congr_fun (tailEquiv_d P a n c) ((tailEquiv P a n c).symm x)).trans
      (congrArg (tailD P a n c) ((tailEquiv P a n c).apply_symm_apply x))

/-- Total grading does not change the already constructed internal differential. -/
theorem internalComplex_d : (internalComplex P).d = internalD P :=
  congrArg (fun f : ∀ n, Layer P n →ₗ[k] Layer P n => DirectSum.lmap f)
    (funext fun n => congrArg
      (fun f : ∀ a, Tail P a n a →ₗ[k] Tail P a n a => DirectSum.lmap f)
      (funext fun a => normalizedTail_d P a n a))

/-- The internal differential has bidegree `(1,0)` on actual normalized chains. -/
theorem internalD_mem {h q : ℤ} {x : Chains P} (hx : x ∈ degree P h q) :
    internalD P x ∈ degree P (h + 1) q := by
  exact (congrArg (fun d : Chains P →ₗ[k] Chains P =>
    d x ∈ degree P (h + 1) q) (internalComplex_d P)).mp
      ((internalComplex P).d_deg h q x hx)

/-- The normalized tail complex at bar length zero is exactly the coefficient grading. -/
theorem normalizedTail_degree_zero (a c : C.Obj) (h q : ℤ) :
    (normalizedTail P a 0 c).deg h q = (P.obj a c).deg h q := by
  exact Submodule.map_id _

/-- The inverse presentation equivalence preserves each homogeneous component. -/
theorem normalizedTail_symm_mem (a : C.Obj) (n : ℕ) (c : C.Obj)
    {h q : ℤ} {x : Tail P a n c} (hx : x ∈ (normalizedTail P a n c).deg h q) :
    (tailEquiv P a n c).symm x ∈ (tailComplex P a n c).deg h q :=
  (GComplex.transportInv (tailComplex P a n c) (tailEquiv P a n c)).deg_le h q hx

open Classical in
/-- The grading equivalence retains the actual bar generator and every object label. -/
theorem tailEquiv_gen (a : C.Obj) (n : ℕ) (b c : C.Obj)
    (f : Reduced C b c) (x : (tailComplex P a n b).V) :
    tailEquiv P a (n + 1) c
      (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
        (tailComplex P a n b)) b (f ⊗ₜ x)) =
      GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
        (normalizedTail P a n b)) b (f ⊗ₜ (tailEquiv P a n b) x) :=
  DirectSum.lmap_lof (fun b => TensorProduct.map
    (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
    (tailEquiv P a n b).toLinearMap) b (f ⊗ₜ x)

/-- Prepending a letter adds its homological degree minus one and its quantum degree.
Iterating this formula subtracts exactly the bar length (F l.214-216). -/
theorem prepend_mem (a : C.Obj) (n : ℕ) (b c : C.Obj)
    {f : (C.Hom b c).V} {x : Tail P a n b} {h q r s : ℤ}
    (hf : f ∈ (C.Hom b c).deg h q) (hx : x ∈ (normalizedTail P a n b).deg r s) :
    prepend P a n b c f x ∈ (normalizedTail P a (n + 1) c).deg (h + r - 1) (q + s) := by
  refine ⟨GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
    (tailComplex P a n b)) b (reduce C b c f ⊗ₜ (tailEquiv P a n b).symm x), ?_, ?_⟩
  · exact GComplex.sumIncl_mem _ b
      (GComplex.tmul_mem_tensorDeg _ _
        (show reduce C b c f ∈ ((reducedComplex C b c).shift).deg (h - 1) q from
          (congrArg (fun d : ℤ => reduce C b c f ∈ (reducedComplex C b c).deg d q)
            (sub_add_cancel h 1)).mpr ((reduceHom C b c).deg_le h q hf))
        (normalizedTail_symm_mem P a n b hx) (by omega) rfl)
  · exact (tailEquiv_gen P a n b c (reduce C b c f) ((tailEquiv P a n b).symm x)).trans
      (congrArg (prepend P a n b c f) ((tailEquiv P a n b).apply_symm_apply x))

end ExoticS4.Strict.Trace
