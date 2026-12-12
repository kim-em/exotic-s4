module

public import ExoticS4.Lib.Annular.RadialClosureDG
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# The marked radial bend on the full foam Hom

In the product-strand disk presentation the birth and the closing saddle of X l.4685–4695
normalize the bend of F l.1248–1255. To leave a disk input free as in F l.1539–1545,
a quantum-`q` arrow is bent at its shifted target. Closing this target retains the
same marked foot and commutes with its quantum shift.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A strict bigraded chain isomorphism, as used on the normalized Hom kernels
in F l.812–826. Both directions act on individual chains. -/
structure ChainIso (A B : GComplex k) where
  /-- The forward comparison on the Hom complex. -/
  hom : Hom A B
  /-- The reverse comparison. -/
  inv : Hom B A
  /-- Straightening after bending recovers each chain. -/
  left_inv : Function.LeftInverse inv.f hom.f
  /-- Bending after straightening recovers each chain. -/
  right_inv : Function.RightInverse inv.f hom.f

namespace ChainIso

/-- Normalizing the same quantum shift on both sides retains the inverse maps
of a marked bend (F l.1248–1255). -/
def qshift (e : ChainIso A B) (q : ℤ) : ChainIso (A.qshift q) (B.qshift q) where
  hom := ⟨e.hom.f, e.hom.comm, fun h t => e.hom.deg_le h (t - q)⟩
  inv := ⟨e.inv.f, e.inv.comm, fun h t => e.inv.deg_le h (t - q)⟩
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Assemble the quantum summands of the free-input comparison (F l.1337,
1539–1545). The maps apply to arbitrary finite sums of homogeneous arrows. -/
def sum {ι : Type} {C D : ι → GComplex k} (e : ∀ i, ChainIso (C i) (D i)) :
    ChainIso (GComplex.sum ι C) (GComplex.sum ι D) where
  hom := Hom.sumFamily fun i => (e i).hom
  inv := Hom.sumFamily fun i => (e i).inv
  left_inv x := DFinsupp.ext fun i =>
    (e i).left_inv ((show DirectSum ι (fun j => (C j).V) from x) i)
  right_inv x := DFinsupp.ext fun i =>
    (e i).right_inv ((show DirectSum ι (fun j => (D j).V) from x) i)

end ChainIso

end ExoticS4.GComplex

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

private abbrev withShift (X : FoamCat P k B) (s : ℤ) : FoamCat P k B := { X with shift := s }

private theorem shiftHom_heq {X Y : FoamCat P k B} {a b c d : ℤ} (ha : a = b) (hc : c = d)
    (f : withShift X a ⟶ withShift Y c)
    (g : withShift X b ⟶ withShift Y d) (h : f.val = g.val) : HEq f g :=
  match b, d, ha, hc, g, h with
  | _, _, rfl, rfl, _, h => heq_of_eq (Subtype.ext h)

/-- Passing the quantum shift through the marked closing foot preserves the reindexing
of its ends and the matrix of every foam (F l.1519–1524). -/
theorem shift_close (q : ℤ) :
    FoamCat.shiftFunctor P k (B ⊕ Unit) q ⋙ close =
      close ⋙ FoamCat.shiftFunctor P k B q :=
  Functor.hext
    (fun X => congrArg (withShift (close.obj X)) (add_right_comm X.shift q (-1)))
    (fun X Y _ => shiftHom_heq (X := close.obj X) (Y := close.obj Y)
      (add_right_comm X.shift q (-1)) (add_right_comm Y.shift q (-1)) _ _ rfl)

private theorem mapCx_congr {A D : Type*} [Category A] [Category D] [Preadditive A]
    [Preadditive D] {F G : A ⥤ D} [F.Additive] [G.Additive] (e : F = G) (L : Cx A) :
    (Cx.map F).obj L = (Cx.map G).obj L := e ▸ rfl

/-- Shifting and closing give the same marked finite complex, including its differential
(F l.1519–1524). -/
theorem shift_close_complex (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ) :
    (Cx.map close).obj ((FoamCat.shiftCx q).obj L) =
      (FoamCat.shiftCx q).obj ((Cx.map close).obj L) :=
  mapCx_congr (shift_close q) L

variable (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))

/-- The normalized adjunction evaluated on these two disk inputs (F l.1519–1524). -/
abbrev routedAdjunction :=
  normalizedAdjunction₀ (fun _ : Unit => K) (fun _ : Unit => L)

/-- The birth and closing saddle on quantum-preserving matrices of arbitrary
homological degree (F l.812–826, 1519–1524). -/
def matrixMate :
    GComplex.ChainIso (Cx.homComplex₀ (k := k) ((Cx.map place).obj K) L)
      (Cx.homComplex₀ K ((Cx.map close).obj L)) where
  hom := (routedAdjunction K L).mate (.input ()) (.input ())
  inv := (routedAdjunction K L).unmate (.input ()) (.input ())
  left_inv := (routedAdjunction K L).unmate_mate (.input ()) (.input ())
  right_inv := (routedAdjunction K L).mate_unmate (.input ()) (.input ())

/-- The marked birth and saddle on the quantum-`q` Hom summand, with both disk
complexes free (F l.1248–1255, 1519–1528). -/
def mateQ (q : ℤ) :
    GComplex.ChainIso (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
      (FoamCat.homComplexQ K ((Cx.map close).obj L) q) :=
  Eq.ndrec (motive := fun Z => GComplex.ChainIso _ ((Cx.homComplex₀ (k := k) K Z).qshift q))
    ((matrixMate K ((FoamCat.shiftCx q).obj L)).qshift q) (shift_close_complex L q)

/-- The normalized marked bend on the full bigraded Hom of the routed product
strand (F l.1539–1545, X l.4685–4695). Its inverse straightens by the closing saddle. -/
def gradedMate :
    GComplex.ChainIso (FoamCat.homComplex ((Cx.map place).obj K) L)
      (FoamCat.homComplex K ((Cx.map close).obj L)) :=
  GComplex.ChainIso.sum (mateQ K L)

/-- A homogeneous collar arrow stays in the same labelled summand when bent
(F l.1519–1524). -/
theorem gradedMate_hom_incl (q : ℤ) (f : (FoamCat.homComplexQ ((Cx.map place).obj K) L q).V) :
    (gradedMate K L).hom.f (FoamCat.homIncl _ _ q f) =
      FoamCat.homIncl _ _ q ((mateQ K L q).hom.f f) :=
  GComplex.Hom.sumFamily_incl (fun t => (mateQ K L t).hom) q f

/-- Straightening uses the inverse marked saddle in the very same quantum
summand (F l.1522–1528). -/
theorem gradedMate_inv_incl (q : ℤ) (g : (FoamCat.homComplexQ K ((Cx.map close).obj L) q).V) :
    (gradedMate K L).inv.f (FoamCat.homIncl _ _ q g) =
      FoamCat.homIncl _ _ q ((mateQ K L q).inv.f g) :=
  GComplex.Hom.sumFamily_incl (fun t => (mateQ K L t).inv) q g

/-- The comparison on the routed collar induces an isomorphism on bigraded
cohomology (F l.1539–1545). -/
theorem gradedMate_quasiIso : (gradedMate K L).hom.QuasiIso :=
  (gradedMate K L).hom.quasiIso_of_bijective
    ⟨(gradedMate K L).left_inv.injective, (gradedMate K L).right_inv.surjective⟩

end ExoticS4.Annular.RadialClosure
