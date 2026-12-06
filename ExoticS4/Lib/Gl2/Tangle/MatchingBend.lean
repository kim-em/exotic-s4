module

public import ExoticS4.Lib.Movie.SphericalLee
public import ExoticS4.Lib.Gl2.Tangle.HomRetraction

/-!
# The closed Lee state of a matching map

Joining the two matching boundaries determines the relative permutation.
The supported open matrix has only a diagonal, and its normalized diagonal
is a supported vacuum row on this closed web. Both one-term complexes have
zero differential. Matching reductions then give a faithful bend of the
original Hom complex in the matrix model of F l.1295–1303, 1351–1354.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MatchingModel

open CategoryTheory Equiv Web
open ExoticS4.Movie

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {O : Type} [Fintype O] [DecidableEq O] {P : Pigments R} (φ : R →ₐ[k] S)

local notation "Read[" φ "]" => FoamCat.readSpecialization P φ
local notation "EmptyWeb" => (MovieTool.BentMorse.empty (P := P) (k := k) 0)

/-- Close the two fully cut matchings by the permutation of the joined arcs.
Its cycles are the boundary circles in the matching coordinates of F l.1201–1211. -/
def roundedMatching (a b : Arc P k O) : FoamCat P k Empty :=
  ⟨O, ⟨b.perm⁻¹ * a.perm, Function.Embedding.ofIsEmpty⟩, 0⟩

/-- Read a matching arrow as a normalized closed state. The row has a single
vacuum colouring (F l.1196–1211, 1295–1303). -/
def bendEntry (a b : Arc P k O) (n m : ℤ) :
    (Read[φ].obj (obj P a n) ⟶ Read[φ].obj (obj P b m)) →ₗ[k]
      (Read[φ].obj EmptyWeb ⟶ Read[φ].obj (roundedMatching a b)) where
  toFun f := ⟨fun _ => decode (k := k) (P.map φ.toRingHom) f.val, by
    intro σ τ h
    have hdiag : f.val τ τ ≠ 0 := fun hz => h (by
      change (P.map φ.toRingHom).lam (1 : Perm O) τ * f.val τ τ = 0
      rw [hz, mul_zero])
    refine ⟨(fun u => nomatch u), (closed_adm_iff _ _).2 ?_, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
    exact supported_invariant (a := a.perm) (b := b.perm) f.property τ hdiag⟩
  map_add' f g := Subtype.ext (funext fun _ =>
    map_add (decode (k := k) (P.map φ.toRingHom)) f.val g.val)
  map_smul' r f := Subtype.ext (funext fun _ =>
    map_smul (decode (k := k) (P.map φ.toRingHom)) r f.val)

/-- Encoding recovers each supported matching arrow from its vacuum row. -/
theorem bendEntry_injective (a b : Arc P k O) (n m : ℤ) :
    Function.Injective (bendEntry φ a b n m) := by
  intro f g h
  have hd := congrArg (fun u : Read[φ].obj EmptyWeb ⟶ Read[φ].obj (roundedMatching a b) =>
    u.val (fun x => nomatch x)) h
  apply Subtype.ext
  exact (encode_decode (P.map φ.toRingHom) (a := a.perm) (b := b.perm) f.property).symm.trans
    ((congrArg (encode (k := k) (P.map φ.toRingHom)) hd).trans
      (encode_decode (P.map φ.toRingHom) (a := a.perm) (b := b.perm) g.property))


/-- Open the rounded vacuum row in matching coordinates. Multiplication by
the matching seam factor places the coefficients on the supported diagonal
(F l.1201–1211, 1295–1303). -/
def unbendEntry (a b : Arc P k O) (n m : ℤ) :
    (Read[φ].obj EmptyWeb ⟶ Read[φ].obj (roundedMatching a b)) →ₗ[k]
      (Read[φ].obj (obj P a n) ⟶ Read[φ].obj (obj P b m)) where
  toFun f := ⟨encode (k := k) (P.map φ.toRingHom) (f.val (fun x => nomatch x)), by
    rw [encode_apply]
    apply supported_diagonal (W := web a.perm) (W' := web b.perm) rfl
    intro σ hσ
    have hv : f.val (fun x => nomatch x) σ ≠ 0 := fun hv => hσ (by
      change (P.map φ.toRingHom).theta σ * f.val (fun x => nomatch x) σ = 0
      rw [hv, mul_zero])
    have hinv : b.perm⁻¹ * a.perm ∈ colourStabilizer σ :=
      (closed_adm_iff _ _).mp (f.property _ _ hv).2.1
    refine ⟨adm _ _, adm _ _, funext fun j => ?_⟩
    simpa [web, bdIn, Perm.mul_apply] using (hinv (a.perm⁻¹ j)).symm⟩
  map_add' f g := Subtype.ext (map_add (encode (k := k) (P.map φ.toRingHom)) _ _)
  map_smul' r f := Subtype.ext (map_smul (encode (k := k) (P.map φ.toRingHom)) _ _)

/-- Closing after the explicit opening restores the entire supported vacuum
row, with its original sign (F l.1296–1303). -/
@[simp]
theorem bendEntry_unbendEntry (a b : Arc P k O) (n m : ℤ)
    (f : Read[φ].obj EmptyWeb ⟶ Read[φ].obj (roundedMatching a b)) :
    bendEntry φ a b n m (unbendEntry φ a b n m f) = f := by
  apply Subtype.ext
  funext σ
  have hσ : σ = (fun x => nomatch x) := funext fun x => nomatch x
  subst σ
  exact decode_encode _ _

/-- The two one-term matching operations are mutually inverse, with the
same normalization at the two banks (F l.1296–1303). -/
def bendEntryEquiv (a b : Arc P k O) (n m : ℤ) :
    (Read[φ].obj (obj P a n) ⟶ Read[φ].obj (obj P b m)) ≃ₗ[k]
      (Read[φ].obj EmptyWeb ⟶ Read[φ].obj (roundedMatching a b)) :=
  { bendEntry φ a b n m with
    invFun := unbendEntry φ a b n m
    left_inv := fun _ => bendEntry_injective φ a b n m (bendEntry_unbendEntry φ a b n m _)
    right_inv := bendEntry_unbendEntry φ a b n m }

omit [DecidableEq O] in
private theorem specialize_generated (π : Perm O) (x : ColFun O R) (hx : x ∈ P.homSub k π) :
    (fun σ => φ (x σ)) ∈ (P.map φ.toRingHom).homSub k π := by
  let eval : ColFun O R →ₗ[k] ColFun O S := LinearMap.pi fun σ =>
    φ.toLinearMap.comp (LinearMap.proj σ)
  change x ∈ ((P.map φ.toRingHom).homSub k π).comap eval
  apply (show P.homSub k π ≤ _ from ?_) hx
  rw [P.homSub_eq_span, Pigments.dottedSpan, Submodule.span_le]
  rintro _ ⟨⟨j, u⟩, rfl⟩
  change eval (P.tee ^ j * P.dotted π u) ∈ (P.map φ.toRingHom).homSub k π
  rw [(P.map φ.toRingHom).homSub_eq_span]
  apply Submodule.subset_span
  refine ⟨(j, u), funext fun σ => ?_⟩
  change ((P.map φ.toRingHom).teeVal ^ j * (P.map φ.toRingHom).dotted π u σ) =
    φ (P.teeVal ^ j * P.dotted π u σ)
  rw [map_mul, map_pow, P.map_dotted φ, P.map_teeVal φ]

/-- The bend of an actual specialized foam lands in the generated ground
module of the closed web, even over a larger pigment ring (F l.1196–1200). -/
theorem bendEntry_generated (a b : Arc P k O) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    (bendEntry φ a b n m (Read[φ].map f)).val (fun x => nomatch x) ∈
      (P.map φ.toRingHom).homSub k (b.perm⁻¹ * a.perm) := by
  have h := specialize_generated φ _ _ (decodeHom P a b n m f).property
  rw [decodeHom_val] at h
  have he (σ : O → Bool) : (P.map φ.toRingHom).lam (1 : Perm O) σ * φ (f.val σ σ) =
      φ (P.lam (1 : Perm O) σ * f.val σ σ) := by rw [map_mul, P.map_lam φ]
  change (fun σ => (P.map φ.toRingHom).lam (1 : Perm O) σ * φ (f.val σ σ)) ∈ _
  rw [funext he]
  exact h

variable {C : Type}

/-- In the specialized one-term complexes, taking the unique entry gives
an equivalence from Hom homology to the actual supported arrow module. -/
def flatEntry (X Y : FoamCat P k C) :
    (Cx.homComplex₀ (k := k) ((Cx.map Read[φ]).obj (Cx.single X 0))
      ((Cx.map Read[φ]).obj (Cx.single Y 0))).H ≃ₗ[k] (Read[φ].obj X ⟶ Read[φ].obj Y) := by
  let A := Cx.homComplex₀ (k := k) ((Cx.map Read[φ]).obj (Cx.single X 0))
    ((Cx.map Read[φ]).obj (Cx.single Y 0))
  have hd : A.d = 0 := by
    apply LinearMap.ext
    intro f
    let K := (Cx.map Read[φ]).obj (Cx.single X 0)
    let L := (Cx.map Read[φ]).obj (Cx.single Y 0)
    have hK : K.d = 0 := Cx.mapMat_map_zero Read[φ] _ _
    have hL : L.d = 0 := Cx.mapMat_map_zero Read[φ] _ _
    exact (Cx.homDifferential_apply (k := k) K L f).trans (by rw [hK, hL]; simp)
  let entry : A.V ≃ₗ[k] (Read[φ].obj X ⟶ Read[φ].obj Y) :=
    { toFun := fun f => f () ()
      invFun := fun f _ _ => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearEquiv.ofBijective _ (A.clsMap_bijective hd)).symm.trans entry

private theorem flatEntry_class (X Y : FoamCat P k C)
    (f : (Cx.map Read[φ]).obj (Cx.single X 0) ⟶ (Cx.map Read[φ]).obj (Cx.single Y 0)) :
    flatEntry φ X Y (Cx.chainClass₀ f) = f.f () () := by
  apply (flatEntry φ X Y).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable {D E : Diagram P k O} {a b : Arc P k O} {n m : ℤ}

/-- The bend on homology after the specified signed matching reductions. It
uses the normalized diagonal and the class in the actual closed vacuum Hom
(F l.1295–1303, 1347–1354). -/
def matchingBend (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m))) :
    (Cx.homComplex₀ (k := k) ((Cx.map Read[φ]).obj D.complex)
      ((Cx.map Read[φ]).obj E.complex)).H →ₗ[k]
      (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H :=
  let r := Cx.homDeformationRetract (k := k) (left.equiv.map Read[φ])
    (right.equiv.map Read[φ]) (fun _ => rfl) (fun _ => rfl)
  (flatEntry φ EmptyWeb (roundedMatching a b)).symm.toLinearMap ∘ₗ bendEntry φ a b n m ∘ₗ
    (flatEntry φ (obj P a n) (obj P b m)).toLinearMap ∘ₗ r.project.mapH

/-- The signed matching reductions and the diagonal decoder lose no class.
This includes the degree-zero faithfulness required in F l.1351–1354. -/
theorem matchingBend_injective (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m))) :
    Function.Injective (matchingBend φ left right) := by
  let r := Cx.homDeformationRetract (k := k) (left.equiv.map Read[φ])
    (right.equiv.map Read[φ]) (fun _ => rfl) (fun _ => rfl)
  exact (flatEntry φ EmptyWeb (roundedMatching a b)).symm.injective.comp
    ((bendEntry_injective φ a b n m).comp
      ((flatEntry φ (obj P a n) (obj P b m)).injective.comp r.project_quasiIso.1))


/-- The inverse bend on the supported homology uses the same matching
reductions and the explicit inverse normalized row. This supplies the two
algebraic directions in every reduced matching coordinate (F l.1296–1303). -/
def matchingBendEquiv (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m))) :
    (Cx.homComplex₀ (k := k) ((Cx.map Read[φ]).obj D.complex)
      ((Cx.map Read[φ]).obj E.complex)).H ≃ₗ[k]
      (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H :=
  let r := Cx.homDeformationRetract (k := k) (left.equiv.map Read[φ])
    (right.equiv.map Read[φ]) (fun _ => rfl) (fun _ => rfl)
  ((LinearEquiv.ofBijective r.project.mapH r.project_quasiIso).trans
    ((flatEntry φ (obj P a n) (obj P b m)).trans (bendEntryEquiv φ a b n m))).trans
    (flatEntry φ EmptyWeb (roundedMatching a b)).symm

@[simp]
theorem matchingBendEquiv_apply (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    (x : (Cx.homComplex₀ (k := k) ((Cx.map Read[φ]).obj D.complex)
      ((Cx.map Read[φ]).obj E.complex)).H) :
    matchingBendEquiv φ left right x = matchingBend φ left right x := rfl

/-- Compute the closed vacuum class of an arbitrary chain map in the specified
matching coordinates. The same formula reads either signed slide composite
with its own reductions (F l.1295–1303, 1346–1354). -/
theorem matchingBend_chainClass (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    (f : (Cx.map Read[φ]).obj D.complex ⟶ (Cx.map Read[φ]).obj E.complex) :
    flatEntry φ EmptyWeb (roundedMatching a b) (matchingBend φ left right (Cx.chainClass₀ f)) =
      bendEntry φ a b n m ((((left.equiv.map Read[φ]).inv ≫ f) ≫
        (right.equiv.map Read[φ]).hom).f () ()) := by
  let V := flatEntry φ EmptyWeb (roundedMatching a b)
  let r := Cx.homDeformationRetract (k := k) (left.equiv.map Read[φ])
    (right.equiv.map Read[φ]) (fun _ => rfl) (fun _ => rfl)
  let g := ((left.equiv.map Read[φ]).inv ≫ f) ≫ (right.equiv.map Read[φ]).hom
  change V (V.symm (bendEntry φ a b n m
    (flatEntry φ (obj P a n) (obj P b m) (r.project.mapH (Cx.chainClass₀ f))))) = _
  rw [V.apply_symm_apply]
  apply congrArg (bendEntry φ a b n m)
  exact flatEntry_class φ (obj P a n) (obj P b m) g

end ExoticS4.Gl2.Tangle.MatchingModel
