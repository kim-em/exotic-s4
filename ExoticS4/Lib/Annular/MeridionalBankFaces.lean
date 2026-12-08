module

public import ExoticS4.Lib.Annular.ArcChains
public import ExoticS4.Lib.Gl2.Tangle.MatchingDecoder
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Strict.BarRightUnit

/-!
# The two open boundary faces in the matching disk

For the meridional cut of a positive and a negative product core the bent
endomorphism disk has four feet (X 1748–1760, 3982–3996). In that disk the
two outer matching webs and their shifts may be chosen independently. The
two length-one faces use the composites of reduced foam representatives on
the respective boundary sides. Contracting the representable collar in F 572–576
gives the same triple composite. The comparison here starts at the bent disk.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Annular.MeridionalBank

open CategoryTheory Tangle Tangle.MatchingModel DGCat Strict TensorProduct

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  (P : Pigments R) (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

local notation "D" => matchingDisk hT r
local notation "Δ" => Bimodule.diagonal D

/-- A shifted reduced matching web on a marked boundary side (X 3982–3996). -/
abbrev bank (a : Matching m) (i : ℤ) :=
  (FoamCat₀.reduce P k _).obj (obj P (Matching.toArc P k r a) i)

local notation "W" => bank (k := k) P r

/-- Map a boundary-side foam into its two-ended Hom in the bent disk (F 1198–1200,
1217–1231). All quantum translates are allowed. -/
def read {a b : Matching m} {i j : ℤ} (f : W a i ⟶ W b j) :
    ((D).Hom a b).V := reducedDecode P hT _ _ i j f

/-- Insert the two foams at their shared middle web. The outer source and
target need not agree (F 561–575). -/
def pair {a b c : Matching m} {i j l : ℤ}
    (f : W a i ⟶ W b j) (g : W b j ⟶ W c l) :
    (((Δ).tensor Δ).obj a c).V :=
  (barPair ((D).coyoneda c) ((Δ).left a) b).f (read P hT r g ⊗ₜ[k] read P hT r f)

/-- The collar contraction on open boundary-side foams computes their geometric
vertical composition in the matching disk (F 569–576). -/
theorem contract_pair {a b c : Matching m} {i j l : ℤ}
    (f : W a i ⟶ W b j) (g : W b j ⟶ W c l) :
    ((Bimodule.rightUnitHom Δ).app a c).f (pair P hT r f g) = read P hT r (f ≫ g) :=
  (Bimodule.rightUnitHom_pair Δ a c b _ _).trans (reducedDecode_comp P hT _ _ _ i j l f g).symm

/-- Inserting the two product cylinders at a marked matching and contracting
takes the actual reduced identity foams to the named disk identity (X 1752–1760). -/
theorem contract_cylinder (a : Matching m) (i : ℤ) :
    ((Bimodule.rightUnitHom Δ).app a a).f (pair P hT r (𝟙 (W a i)) (𝟙 _)) =
      (D).id a := by
  rw [contract_pair, Category.id_comp]
  exact reducedDecode_id P hT _ i

/-- The differential of the one-letter crossing between the independent
open ends is the signed difference of the two physical foam stacks.
The positive face keeps the second middle matching and the negative face
keeps the first (F 554–575, X 1752–1760). -/
theorem crossing_faces {a b c d : Matching m} {i j l n : ℤ}
    (f : W a i ⟶ W b j) (g : W b j ⟶ W c l)
    (h : W c l ⟶ W d n) :
    (((Δ).tensor Δ).obj a d).d (crossingWord ((D).coyoneda d) ((Δ).left a)
      (read P hT r h) (read P hT r g) (read P hT r f)) =
      pair P hT r (f ≫ g) h - pair P hT r f (g ≫ h) := by
  refine (crossingWord_boundary ((D).coyoneda d) ((Δ).left a)
    (read P hT r h) (read P hT r g) (read P hT r f) rfl rfl rfl).trans ?_
  exact congrArg₂ (· - ·)
    (congrArg (fun u => (barPair ((D).coyoneda d) ((Δ).left a) c).f
      (read P hT r h ⊗ₜ[k] u)) (reducedDecode_comp P hT _ _ _ i j l f g).symm)
    (congrArg (fun u => (barPair ((D).coyoneda d) ((Δ).left a) b).f
      (u ⊗ₜ[k] read P hT r f)) (reducedDecode_comp P hT _ _ _ j l n g h).symm)

/-- Both absorbed pairs contract to the same composite of the three original
foams before taking fractions (F 563–576). -/
theorem contract_faces {a b c d : Matching m} {i j l n : ℤ}
    (f : W a i ⟶ W b j) (g : W b j ⟶ W c l)
    (h : W c l ⟶ W d n) :
    let collapse := ((Bimodule.rightUnitHom Δ).app a d).f
    collapse (pair P hT r (f ≫ g) h) = read P hT r (f ≫ g ≫ h) ∧
      collapse (pair P hT r f (g ≫ h)) = read P hT r (f ≫ g ≫ h) := by
  exact ⟨(contract_pair P hT r (f ≫ g) h).trans (congrArg (read P hT r) (Category.assoc f g h)),
    contract_pair P hT r f (g ≫ h)⟩

end ExoticS4.Gl2.Annular.MeridionalBank
