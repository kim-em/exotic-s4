import ExoticS4.Paper.Manifold.PlanarHandlebodyFreeGroup
import ExoticS4.Paper.Manifold.KnotBarHamiltonianBasis

/-! # Cumulative products form a common free basis

For X 1493–1496 and 1512–1522, replacing ordered hole generators by
successive cumulative products is a free-group automorphism. This module
proves the algebraic change of basis on the actual solid group. Identifying
it with the gap-crossing paths and the constructed smooth cuffs is a
separate geometric statement.
-/

open TauCeti Function
open scoped OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Successive products of the first `k` ordered abstract generators;
after rank `g` the product is constant (X 1493–1496). -/
def cumulativeWord (g : ℕ) : ℕ → FreeGroup (Fin g)
  | 0 => 1
  | k + 1 => cumulativeWord g k * if h : k < g then FreeGroup.of ⟨k,h⟩ else 1

/-- Send each generator to the product ending at that generator
(X 1493–1496). -/
def cumulativeHom (g : ℕ) : FreeGroup (Fin g) →* FreeGroup (Fin g) :=
  FreeGroup.lift (fun i => cumulativeWord g (i.val + 1))

/-- Differences of consecutive abstract generators give the inverse
substitution (X 1493–1496). -/
def successiveDifference {g : ℕ} (i : Fin g) : FreeGroup (Fin g) :=
  if h : i.val = 0 then FreeGroup.of i
    else (FreeGroup.of ⟨i.val - 1, by omega⟩)⁻¹ * FreeGroup.of i

/-- The inverse homomorphism to the cumulative substitution
(X 1493–1496). -/
def successiveDifferenceHom (g : ℕ) : FreeGroup (Fin g) →* FreeGroup (Fin g) :=
  FreeGroup.lift successiveDifference

/-- The inverse substitution telescopes on every complete cumulative
product (X 1493–1496). -/
theorem successiveDifferenceHom_cumulativeWord (g k : ℕ) (hk : k < g) :
    successiveDifferenceHom g (cumulativeWord g (k + 1)) = FreeGroup.of ⟨k,hk⟩ := by
  induction k with
  | zero => simp [cumulativeWord, successiveDifferenceHom, successiveDifference, hk]
  | succ k ih =>
    rw [cumulativeWord, map_mul, dite_eq_left hk]
    rw [ih (by omega)]
    simp [successiveDifferenceHom, successiveDifference]

/-- The cumulative substitution cancels the difference substitution on
every generator (X 1493–1496). -/
theorem cumulativeHom_successiveDifference {g : ℕ} (i : Fin g) :
    cumulativeHom g (successiveDifference i) = FreeGroup.of i := by
  by_cases hi : i.val = 0
  · simp [successiveDifference, hi, cumulativeHom, cumulativeWord]
  · simp only [successiveDifference, hi, ↓reduceDIte, map_mul, map_inv,
      cumulativeHom, FreeGroup.lift_apply_of]
    rw [show i.val - 1 + 1 = i.val by omega, cumulativeWord]
    simp [i.isLt]


/-- The cumulative substitution is a free-group automorphism
(X 1493–1496). Its inverse consists of consecutive differences. -/
def cumulativeBasisChange (g : ℕ) : FreeGroup (Fin g) ≃* FreeGroup (Fin g) where
  toFun := cumulativeHom g
  invFun := successiveDifferenceHom g
  left_inv := fun w => congrArg (fun f : FreeGroup (Fin g) →* FreeGroup (Fin g) => f w)
    (FreeGroup.ext_hom ((successiveDifferenceHom g).comp (cumulativeHom g))
      (MonoidHom.id _) (fun i => by
        simpa only [MonoidHom.comp_apply, cumulativeHom, FreeGroup.lift_apply_of,
          MonoidHom.id_apply] using successiveDifferenceHom_cumulativeWord g i.val i.isLt))
  right_inv := fun w => congrArg (fun f : FreeGroup (Fin g) →* FreeGroup (Fin g) => f w)
    (FreeGroup.ext_hom ((cumulativeHom g).comp (successiveDifferenceHom g))
      (MonoidHom.id _) (fun i => by
        simpa only [MonoidHom.comp_apply, successiveDifferenceHom, FreeGroup.lift_apply_of,
          MonoidHom.id_apply] using cumulativeHom_successiveDifference i))
  map_mul' := (cumulativeHom g).map_mul

/-- The common cumulative basis of the actual solid group
(X 1493–1496). This definition does not assert a geometric crossing formula. -/
def cumulativeSolidBasis (g : ℕ) :
    FreeGroup (Fin g) ≃* Loops (Solid g) (cutBasepoint g) :=
  (cumulativeBasisChange g).trans (exists_cutFreeBasis_dual g).choose

/-- The cumulative class assigned to each real gap, including gap zero
(X 1493–1496). -/
def cumulativeSolidWord {g : ℕ} (i : Fin (g + 1)) : Loops (Solid g) (cutBasepoint g) :=
  (exists_cutFreeBasis_dual g).choose (cumulativeWord g i.val)

/-- The leftmost gap has the identity word (X 1494–1495). -/
@[simp] theorem cumulativeSolidWord_zero (g : ℕ) :
    cumulativeSolidWord (0 : Fin (g + 1)) = 1 := by
  exact map_one (exists_cutFreeBasis_dual g).choose

/-- The nonreference gap words are a free basis (X 1493–1496). -/
theorem cumulativeSolidBasis_of {g : ℕ} (i : Fin g) :
    cumulativeSolidBasis g (FreeGroup.of i) = cumulativeSolidWord i.succ := by
  exact congrArg (exists_cutFreeBasis_dual g).choose (FreeGroup.lift_apply_of)

/-- Consecutive cumulative words differ by the actual disk-dual class
(X 1493–1496). This specifies the multiplication convention explicitly. -/
theorem cumulativeSolidWord_succ {g : ℕ} (i : Fin g) :
    cumulativeSolidWord i.succ = cumulativeSolidWord i.castSucc * cutDualLoop i := by
  change (exists_cutFreeBasis_dual g).choose (cumulativeWord g (i.val + 1)) = _
  rw [cumulativeWord, dite_eq_left i.isLt, map_mul, (exists_cutFreeBasis_dual g).choose_spec]
  rfl

/-- Relabel the common cumulative free basis by the original nonreference
triangulation vertices (X 1493–1496, 1512–1522). -/
def gapFreeBasis (n : ℕ) : FreeGroup (Pants.BasisLabel n) ≃*
    Loops (Solid (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  (FreeGroup.freeGroupCongr (Pants.hamiltonianHoleEquiv n)).trans
    (cumulativeSolidBasis (Pants.genus n))

/-- The word assigned to a vertex is the cumulative class of its gap
(X 1493–1496). -/
def gapVertexWord {n : ℕ} (v : Pants.Vertex n) :
    Loops (Solid (Pants.genus n)) (cutBasepoint (Pants.genus n)) :=
  cumulativeSolidWord (Pants.hamiltonianEquiv n v)

/-- Vertex zero remains the common reference gap (X 1494–1495). -/
@[simp] theorem gapVertexWord_zero (n : ℕ) : gapVertexWord (n := n) (.inl 0) = 1 := by
  simp only [gapVertexWord, Pants.hamiltonianEquiv_zero, cumulativeSolidWord_zero]

/-- Original basis labels retain the original vertex assignment
(X 1493–1496). -/
theorem gapFreeBasis_of {n : ℕ} (j : Pants.BasisLabel n) :
    gapFreeBasis n (FreeGroup.of j) = gapVertexWord (Pants.basisVertex j) := by
  change cumulativeSolidBasis (Pants.genus n)
    (FreeGroup.map (Pants.hamiltonianHoleEquiv n) (FreeGroup.of j)) = _
  rw [FreeGroup.map.of, cumulativeSolidBasis_of, Pants.hamiltonianHoleEquiv_succ]
  rfl

/-- The same common basis realizes every abstract vertex word
(X 1493–1496). -/
theorem gapFreeBasis_vertexWord {n : ℕ} (v : Pants.Vertex n) :
    gapFreeBasis n (Pants.vertexWord v) = gapVertexWord v := by
  by_cases hv : v = .inl 0
  · simp only [hv, Pants.vertexWord_zero, map_one, gapVertexWord_zero]
  · have he : Pants.basisVertex ((Pants.basisVertexEquiv n).symm ⟨v,hv⟩) = v :=
      congrArg Subtype.val ((Pants.basisVertexEquiv n).apply_symm_apply ⟨v,hv⟩)
    simpa only [Pants.vertexWord, dite_eq_right hv, he] using
      gapFreeBasis_of ((Pants.basisVertexEquiv n).symm ⟨v,hv⟩)

/-- All prescribed abstract cuff words use one common basis for both
pages (X 1493–1496). This is not yet the class of `drawingGapCuff`. -/
theorem gapFreeBasis_cuffWord {n : ℕ} (e : Pants.Edge n) :
    gapFreeBasis n (Pants.cuffWord e) =
      gapVertexWord (Pants.edge e).1 * (gapVertexWord (Pants.edge e).2)⁻¹ := by
  simp only [Pants.cuffWord, map_mul, map_inv, gapFreeBasis_vertexWord]

/-- The three cyclic vertex differences satisfy the oriented pants
relation (X 1493–1496), as an equality in the actual solid group. -/
theorem gapVertexWord_triangle {n : ℕ} (P : Pants.Face n) :
    (gapVertexWord (Pants.face P 0) * (gapVertexWord (Pants.face P 1))⁻¹) *
      (gapVertexWord (Pants.face P 1) * (gapVertexWord (Pants.face P 2))⁻¹) *
      (gapVertexWord (Pants.face P 2) * (gapVertexWord (Pants.face P 0))⁻¹) = 1 := by
  group

end ExoticS4.KnotBar.PlanarHandlebody
