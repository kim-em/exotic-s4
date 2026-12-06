module

public import ExoticS4.Lib.Annular.MeridionalBankFaces
public import ExoticS4.Paper.Sewing.KnotCapBoundary

/-!
# Signed matching-disk test of the compression boundary descent

The two actual reduced foam stacks from the meridional disk give the same
value under strict boundary descent. The outer reduced webs and their
quantum shifts remain independent (F l.554–576, X l.3613–3619).
-/

public noncomputable section

namespace ExoticS4.Sewing

open CategoryTheory DGCat Strict TensorProduct
open Gl2 Gl2.Annular Gl2.Tangle Gl2.Tangle.MatchingModel Gl2.Annular.MeridionalBank

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  (P : Pigments R) (hT : Transcendental k P.teeVal) {n : ℕ} (r : Matching n)
  {D : DGCat k} (F : DGFunctor (matchingDisk hT r) D)

local notation "W" => bank (k := k) P r
local notation "J" => matchingDisk hT r

/-- Boundary descent evaluates both signed matching-disk faces as the
same triple foam composition, with the original independent outer ends
(F l.554–576, X l.3613–3619). -/
theorem knotCapDiskFaces {a b c d : Matching n} {i j l m : ℤ}
    (f : W a i ⟶ W b j) (g : W b j ⟶ W c l) (h : W c l ⟶ W d m) :
    let eval := ((CompressionBoundaryReading.product F).descend.app a d).f
    let value := (F.map a d).f (read P hT r (f ≫ g ≫ h))
    eval (pair P hT r (f ≫ g) h) = value ∧ eval (pair P hT r f (g ≫ h)) = value := by
  let E := CompressionBoundaryReading.product F
  refine ⟨(E.descend_pair a d c _ _).trans ?_, (E.descend_pair a d b _ _).trans ?_⟩
  · change (F.map a d).f ((J).compL a c d (read P hT r h) (read P hT r (f ≫ g))) = _
    exact congrArg (F.map a d).f ((reducedDecode_comp P hT _ _ _ i l m (f ≫ g) h).symm.trans
      (congrArg (read P hT r) (Category.assoc f g h)))
  · change (F.map a d).f ((J).compL a b d (read P hT r (g ≫ h)) (read P hT r f)) = _
    exact congrArg (F.map a d).f (reducedDecode_comp P hT _ _ _ i j m f (g ≫ h)).symm

end ExoticS4.Sewing
