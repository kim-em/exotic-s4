module

public import ExoticS4.Lib.Annular.RadialGradedMate

/-!
# Routed radial closure in the homogeneous special fibre

The routed disk bend of X lines 4685–4695 specializes through the
homogeneous degree-four relation of F lines 1198–1199. Its reduced unit
and counit give inverse maps on the full bigraded Homs of finite complexes.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialClosure
open CategoryTheory ExoticS4.Gl2 ExoticS4.Gl2.Tangle
open scoped Web

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Placement preserves the degree of the factor of T in a homogeneous relation
even in the presence of the new marked feet (X lines 4685–4691). -/
theorem place_teeRel {X Y : FoamCat P k B} {f g : X ⟶ Y} (h : FoamCat.teeRel f g) :
    FoamCat.teeRel (place.map f) (place.map g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
  let strand := FoamCat.curlCore (P := P) (k := k)
  refine mem_teeFoamSub.2 ⟨Web.tmul N strand.web.proj, (hN.tmul (IsFoam.id strand.web)).of_eq
    (by change _ = (Y.shift + 0) - (X.shift + 0) - 4; omega), ?_⟩
  ext σ τ
  have hentry := congrFun (congrFun heq (σ ∘ Sum.inl)) (τ ∘ Sum.inl)
  change P.teeVal * (N _ _ * strand.web.proj _ _) =
    f.val _ _ * strand.web.proj _ _ - g.val _ _ * strand.web.proj _ _
  rw [← mul_assoc, show P.teeVal * N _ _ = _ from hentry, Matrix.sub_apply, sub_mul]

/-- Closing keeps the reindexing projector on the factor of T, and the two
closure shifts cancel in its degree (X lines 4689–4693). -/
theorem close_teeRel {X Y : FoamCat P k (B ⊕ Unit)} {f g : X ⟶ Y} (h : FoamCat.teeRel f g) :
    FoamCat.teeRel (close.map f) (close.map g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
  let Q := ((X.web.reindex Function.Embedding.inl).proj : Matrix _ _ R)
  refine mem_teeFoamSub.2 ⟨Q ⬝ N, (IsFoam.reindex Function.Embedding.inl hN).of_eq
    (by change _ = (Y.shift + -1) - (X.shift + -1) - 4; omega), ?_⟩
  change P.teeVal • (Q ⬝ N) = Q ⬝ f.val - Q ⬝ g.val
  rw [← Matrix.mul_smul, heq, Matrix.mul_sub]

namespace Fibre

local notation "Q₀" => FoamCat₀.reduce P k B
local notation "Q₁" => FoamCat₀.reduce P k (B ⊕ Unit)

/-- The placement of the product strand in the degree-aware reduced foam category. -/
def place : FoamCat₀ P k B ⥤ FoamCat₀ P k (B ⊕ Unit) :=
  CategoryTheory.Quotient.lift FoamCat.teeRel (RadialClosure.place ⋙ Q₁)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (place_teeRel h)

/-- The reduced closing functor with its quantum shift. -/
def close : FoamCat₀ P k (B ⊕ Unit) ⥤ FoamCat₀ P k B :=
  CategoryTheory.Quotient.lift FoamCat.teeRel (RadialClosure.close ⋙ Q₀)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (close_teeRel h)

instance : (place (P := P) (k := k) (B := B)).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) g
    exact congrArg (Q₁).map (RadialClosure.place.map_add (f := f) (g := g))

instance : (place (P := P) (k := k) (B := B)).Linear k where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    exact congrArg (Q₁).map (RadialClosure.place.map_smul r f)

instance : (close (P := P) (k := k) (B := B)).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) g
    exact congrArg (Q₀).map (RadialClosure.close.map_add (f := f) (g := g))

instance : (close (P := P) (k := k) (B := B)).Linear k where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    exact congrArg (Q₀).map (RadialClosure.close.map_smul r f)

/-- The placed adjunction after T = 0, obtained from the undotted birth
and foot saddle, including their triangle identities (X lines 4685–4695). -/
def adjunction : (place (P := P) (k := k) (B := B)) ⊣ close where
  unit :=
    { app X := (Q₀).map (RadialClosure.adjunction.unit.app X.as)
      naturality {X Y} f := by
        obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
        exact ((Q₀).map_comp ..).symm.trans ((congrArg (Q₀).map
          (RadialClosure.adjunction.unit.naturality f)).trans ((Q₀).map_comp ..)) }
  counit :=
    { app Y := (Q₁).map (RadialClosure.adjunction.counit.app Y.as)
      naturality {X Y} f := by
        obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
        exact ((Q₁).map_comp ..).symm.trans ((congrArg (Q₁).map
          (RadialClosure.adjunction.counit.naturality f)).trans ((Q₁).map_comp ..)) }
  left_triangle_components X := ((Q₁).map_comp ..).symm.trans ((congrArg (Q₁).map
    (RadialClosure.adjunction.left_triangle_components X.as)).trans ((Q₁).map_id _))
  right_triangle_components Y := ((Q₀).map_comp ..).symm.trans ((congrArg (Q₀).map
    (RadialClosure.adjunction.right_triangle_components Y.as)).trans ((Q₀).map_id _))

/-- The mate of a foam representative is represented by its original disk bend
(X lines 4685–4692). -/
theorem homEquiv_reduce {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (f : RadialClosure.place.obj X ⟶ Y) :
    adjunction.homEquiv ((Q₀).obj X) ((Q₁).obj Y) ((Q₁).map f) =
      (Q₀).map (RadialClosure.adjunction.homEquiv X Y f) := by
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, Functor.map_comp]
  rfl

/-- The identity cylinder identifying the cancelled shifts on the first summand. -/
def unitCylinder (X : FoamCat P k B) : X ⟶ (X.shiftBy (-1)).shiftBy 1 :=
  FoamCat.homMk X.web.proj ((IsFoam.id X.web).of_eq
    (show 0 = (X.shift + -1 + 1) - X.shift by omega))

/-- The two components of the reduced birth in the routed circle splitting are
represented by the identity cylinder and zero (X lines 4692–4695). -/
theorem unit_components (X : FoamCat P k B) :
    adjunction.unit.app ((Q₀).obj X) ≫ (Q₀).map (closedCircleIso X).hom ≫
        (Q₀).map (X.shiftBy (-1)).circleDotCap = (Q₀).map (unitCylinder X) ∧
    adjunction.unit.app ((Q₀).obj X) ≫ (Q₀).map (closedCircleIso X).hom ≫
        (Q₀).map (X.shiftBy (-1)).circleCap = 0 := by
  constructor
  · change (Q₀).map (RadialClosure.adjunction.unit.app X) ≫ _ ≫ _ = _
    simpa only [Functor.map_comp] using
      congrArg (Q₀).map (FoamCat.hom_ext (g := unitCylinder X) (RadialClosure.unit_first X))
  · change (Q₀).map (RadialClosure.adjunction.unit.app X) ≫ _ ≫ _ = _
    simpa only [Functor.map_comp, Functor.map_zero] using
      congrArg (Q₀).map (RadialClosure.unit_second X)

/-- Reduced closing commutes with the quantum shift (F lines 1519–1524). -/
theorem shift_close (q : ℤ) :
    FoamCat₀.shiftFunctor P k (B ⊕ Unit) q ⋙ close =
      close ⋙ FoamCat₀.shiftFunctor P k B q :=
  CategoryTheory.Quotient.lift_unique' _ _ _
    (congrArg (fun F => F ⋙ Q₀) (RadialClosure.shift_close q))

/-- Shifting and closing give the same reduced finite complex, with the same
entrywise differential (F lines 1519–1524). -/
theorem shift_close_complex (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (q : ℤ) :
    (Cx.map close).obj ((FoamCat₀.shiftCx q).obj L) =
      (FoamCat₀.shiftCx q).obj ((Cx.map close).obj L) := by
  let F := FoamCat₀.shiftFunctor P k (B ⊕ Unit) q ⋙ close
  let G := close ⋙ FoamCat₀.shiftFunctor P k B q
  change (Cx.map F).obj L = (Cx.map G).obj L
  exact congr_obj (shift_close q)
where
  congr_obj {F G : FoamCat₀ P k (B ⊕ Unit) ⥤ FoamCat₀ P k B}
      [F.Additive] [G.Additive] (e : F = G) : (Cx.map F).obj L = (Cx.map G).obj L :=
    e ▸ rfl

variable (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit)))

/-- Apply the reduced unit and counit to arbitrary finite Hom matrices in
quantum degree zero (X lines 4685–4695, F lines 1248–1255). -/
def matrixMate :
    GComplex.ChainIso (Cx.homComplex₀ (k := k) ((Cx.map place).obj K) L)
      (Cx.homComplex₀ K ((Cx.map close).obj L)) :=
  let adj := Cx.AdjunctionOn.normalizedAdjunction₀ (k := k)
    (fun _ : Unit => K) (fun _ : Unit => L) adjunction
  { hom := adj.mate (.input ()) (.input ())
    inv := adj.unmate (.input ()) (.input ())
    left_inv := adj.unmate_mate (.input ()) (.input ())
    right_inv := adj.mate_unmate (.input ()) (.input ()) }

/-- Bend the quantum-`q` Hom summand at its shifted target
(F lines 1519–1528). -/
def mateQ (q : ℤ) :
    GComplex.ChainIso (FoamCat₀.homComplexQ ((Cx.map place).obj K) L q)
      (FoamCat₀.homComplexQ K ((Cx.map close).obj L) q) :=
  Eq.ndrec (motive := fun Z => GComplex.ChainIso _ ((Cx.homComplex₀ (k := k) K Z).qshift q))
    ((matrixMate K ((FoamCat₀.shiftCx q).obj L)).qshift q) (shift_close_complex L q)

/-- The reduced radial bend on the full bigraded Hom complexes of routed disk
inputs (X lines 4685–4695, F lines 1539–1545). -/
def gradedMate :
    GComplex.ChainIso (FoamCat₀.homComplex ((Cx.map place).obj K) L)
      (FoamCat₀.homComplex K ((Cx.map close).obj L)) :=
  GComplex.ChainIso.sum (mateQ K L)

end Fibre
end ExoticS4.Annular.RadialClosure
