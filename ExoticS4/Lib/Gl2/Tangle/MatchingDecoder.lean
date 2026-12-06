/- Normalized matching decoding preserves composition (F l.1217–1231). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingFibre

/-! # The algebra of the normalized matching decoder

The original matrix normalization preserves identities and weighted arc
composition. These formulas apply to actual supported matching foams.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MatchingModel
open CategoryTheory Equiv Web
variable {E : Type} [Fintype E] [DecidableEq E] {R : Type} [CommRing R]
  [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- Normalized decoding preserves the actual matrix product, with the arc Θ weight
(F l.1217–1231). -/
theorem decode_product {a b c : Perm E} {M N : Matrix (E → Bool) (E → Bool) R}
    (hM : Supported (web a) (web b) M) (hN : Supported (web b) (web c) N) :
    decode (k := k) P (M ⬝ N) = decode (k := k) P M * decode (k := k) P N * P.theta := by
  apply encode_injective (k := k) P
  rw [encode_product, encode_decode P hM, encode_decode P hN, encode_decode P (hM.mul hN)]

omit [DecidableEq E] [Invertible (2 : R)] in
/-- The actual identity foam decodes to the original arc identity (F l.1217–1231). -/
theorem decode_identity (a : Perm E) :
    decode (k := k) P (web a).proj = P.lam (1 : Perm E) := by
  simp [decode_apply, Web.proj, chi_pos (adm a _)]

/-- Actual homogeneous matching foams decode into the original arc Hom (F l.1217–1231). -/
def decodeHom (a b : Arc P k E) (n m : ℤ) :
    (obj P a n ⟶ obj P b m) →ₗ[k] (a ⟶ b) :=
  (arcInclusion P a b (m - n)).comp (arcFoamEquiv P a b (m - n)).symm.toLinearMap

/-- The Hom decoder is the original normalized diagonal extraction (F l.1229–1231). -/
@[simp] theorem decodeHom_val (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    (decodeHom P a b n m f).val = decode (k := k) P f.val := by
  exact arcFoamEquiv_symm_val P a b (m - n) f

/-- Decoding reverses the concrete homogeneous representative map (F l.1217–1231). -/
@[simp] theorem decodeHom_arcToFoam (a b : Arc P k E) (n m : ℤ)
    (f : arcDegree P a b (m - n)) :
    decodeHom P a b n m (arcToFoam P a b (m - n) f) = arcInclusion P a b (m - n) f := by
  apply Subtype.ext
  exact (decodeHom_val P a b n m _).trans (decode_encode P f.val)

/-- The homogeneous decoder respects actual composition, at arbitrary matching shifts
(F l.1217–1231). -/
theorem decodeHom_comp (a b c : Arc P k E) (n m l : ℤ)
    (f : obj P a n ⟶ obj P b m) (g : obj P b m ⟶ obj P c l) :
    decodeHom P a c n l (f ≫ g) = decodeHom P a b n m f ≫ decodeHom P b c m l g := by
  apply Subtype.ext
  rw [decodeHom_val, FoamCat.comp_val, Arc.comp_val, decodeHom_val, decodeHom_val]
  exact decode_product P f.property.supported g.property.supported

/-- The homogeneous decoder preserves matching identities (F l.1217–1231). -/
theorem decodeHom_id (a : Arc P k E) (n : ℤ) :
    decodeHom P a a n n (𝟙 (obj P a n)) = 𝟙 a := by
  apply Subtype.ext
  rw [decodeHom_val, FoamCat.id_val, Arc.id_val]
  exact decode_identity P a.perm

/-- Normalized decoding on the actual reduced homogeneous Hom, with values in the
existing total Arc₀ Hom (F l.1198–1200, 1229–1231). -/
def reducedDecode (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ) :
    ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) →ₗ[k]
      ((Arc₀.reduce P k E).obj a ⟶ (Arc₀.reduce P k E).obj b) :=
  (Arc₀.homDeg hT a b (m - n)).subtype.comp (reducedHomEquiv P hT a b n m).toLinearMap

/-- Reduction commutes with the original normalized decoder (F l.1198–1200, 1229–1231). -/
@[simp] theorem reducedDecode_reduce (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    reducedDecode P hT a b n m ((FoamCat₀.reduce P k E).map f) =
      (Arc₀.reduce P k E).map (decodeHom P a b n m f) := by
  obtain ⟨f, rfl⟩ := arcToFoam_surjective P a b (m - n) f
  rw [decodeHom_arcToFoam]
  exact reducedHomEquiv_reduce P hT a b n m f

/-- The actual reduced decoder preserves composition (F l.1198–1200, 1217–1231). -/
theorem reducedDecode_comp (hT : Transcendental k P.teeVal) (a b c : Arc P k E) (n m l : ℤ)
    (f : (FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m))
    (g : (FoamCat₀.reduce P k E).obj (obj P b m) ⟶ (FoamCat₀.reduce P k E).obj (obj P c l)) :
    reducedDecode P hT a c n l (f ≫ g) =
      reducedDecode P hT a b n m f ≫ reducedDecode P hT b c m l g := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := obj P a n) (Y := obj P b m) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := obj P b m) (Y := obj P c l) g
  rw [← Functor.map_comp, reducedDecode_reduce, reducedDecode_reduce, reducedDecode_reduce,
    decodeHom_comp, Functor.map_comp]

/-- The actual reduced decoder preserves identities (F l.1198–1200, 1217–1231). -/
@[simp] theorem reducedDecode_id (hT : Transcendental k P.teeVal) (a : Arc P k E) (n : ℤ) :
    reducedDecode P hT a a n n (𝟙 ((FoamCat₀.reduce P k E).obj (obj P a n))) =
      𝟙 ((Arc₀.reduce P k E).obj a) := by
  rw [← (FoamCat₀.reduce P k E).map_id (obj P a n)]
  rw [reducedDecode_reduce, decodeHom_id, CategoryTheory.Functor.map_id]

end ExoticS4.Gl2.Tangle.MatchingModel
