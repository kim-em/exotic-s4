/- Single matching complexes in the actual reduced foam dg category (F l.1191–1200). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDecoder
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-! # Single matching complexes

The quantum summands of the actual reduced foam Hom complex have one matrix
entry. Evaluation at that entry retains the actual quantum shift.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.MatchingModel
open CategoryTheory Equiv
variable {E : Type} [Fintype E] [DecidableEq E] {R : Type} [CommRing R]
  [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- A matching generator as an actual single foam complex (F l.1191–1195). -/
def matchingCx (a : Arc P k E) : Cx (FoamCat P k E) := Cx.single (obj P a 0) 0

/-- Each quantum summand has one actual reduced homogeneous foam arrow (F l.1193–1200). -/
def singleEntryEquiv (a b : Arc P k E) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V ≃ₗ[k]
      ((FoamCat₀.reduce P k E).obj (obj P a 0) ⟶
        (FoamCat₀.reduce P k E).obj (obj P b (0 + q))) where
  toFun f := f () ()
  invFun f _ _ := f
  left_inv f := by
    funext i j
    cases i
    cases j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential on an actual single-matching quantum summand vanishes
(F l.1193–1194). -/
theorem single_d_zero (a b : Arc P k E) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).d = 0 := by
  ext f
  change Cx.homDifferential (k := k) _ _ f = 0
  rw [Cx.homDifferential_apply]
  simp [matchingCx, FoamCat₀.reduceCx, FoamCat₀.shiftCx, Cx.map, Cx.single, Cx.mapMat_map_zero]

/-- The single-matching matrix Hom is concentrated in homological degree zero
(F l.1193–1194). -/
theorem single_homPart (a b : Arc P k E) (q h : ℤ) :
    Cx.homPart (k := k) (FoamCat₀.reduceCx.obj (matchingCx P a))
      ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj (matchingCx P b))) h =
        if h = 0 then ⊤ else ⊥ := by
  ext f
  by_cases hh : h = 0
  · simp only [hh, ite_true, Submodule.mem_top, iff_true]
    exact fun _ _ _ => rfl
  · rw [ite_eq_right hh, Submodule.mem_bot]
    constructor
    · intro hf
      ext i j
      by_contra he
      exact hh (by simpa only [matchingCx, FoamCat₀.reduceCx, FoamCat₀.shiftCx, Cx.map,
        Cx.single, zero_add] using (hf i j he).symm)
    · exact fun hf => hf.symm ▸ zero_mem _

/-- The actual quantum summand has the expected single bidegree (F l.1193–1200). -/
theorem single_degree (a b : Arc P k E) (q h t : ℤ) :
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).deg h t =
      if t = q then (if h = 0 then ⊤ else ⊥) else ⊥ := by
  simp only [FoamCat.Reduced.homComplexQ, FoamCat₀.homComplexQ, GComplex.qshift,
    Cx.homComplex₀, Cx.homBideg, sub_eq_zero, single_homPart]

/-- Decoding respects addition of quantum labels in actual foam composition
(F l.1196–1200, 1217–1231). -/
theorem decodeHom_compQ (a b c : Arc P k E) (q r : ℤ)
    (f : obj P a 0 ⟶ FoamCat.shiftObj (obj P b 0) q)
    (g : obj P b 0 ⟶ FoamCat.shiftObj (obj P c 0) r) :
    decodeHom P a c 0 (0 + (q + r)) (FoamCat.compQ q r f g) =
      decodeHom P a b 0 (0 + q) f ≫ decodeHom P b c 0 (0 + r) g := by
  apply Subtype.ext
  rw [decodeHom_val, FoamCat.compQ_val, Arc.comp_val, decodeHom_val, decodeHom_val]
  exact decode_product P f.property.supported g.property.supported

/-- Reduced decoding respects the actual quantum-homogeneous composition
(F l.1196–1200, 1217–1231). -/
theorem reducedDecode_compQ (hT : Transcendental k P.teeVal) (a b c : Arc P k E) (q r : ℤ)
    (f : (FoamCat₀.reduce P k E).obj (obj P a 0) ⟶
      (FoamCat₀.reduce P k E).obj (FoamCat.shiftObj (obj P b 0) q))
    (g : (FoamCat₀.reduce P k E).obj (obj P b 0) ⟶
      (FoamCat₀.reduce P k E).obj (FoamCat.shiftObj (obj P c 0) r)) :
    reducedDecode P hT a c 0 (0 + (q + r)) (FoamCat₀.compQ q r f g) =
      reducedDecode P hT a b 0 (0 + q) f ≫ reducedDecode P hT b c 0 (0 + r) g := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := obj P a 0)
    (Y := FoamCat.shiftObj (obj P b 0) q) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := obj P b 0)
    (Y := FoamCat.shiftObj (obj P c 0) r) g
  rw [FoamCat₀.compQ_reduce, reducedDecode_reduce, reducedDecode_reduce, reducedDecode_reduce,
    decodeHom_compQ, CategoryTheory.Functor.map_comp]

end ExoticS4.Gl2.Tangle.MatchingModel

