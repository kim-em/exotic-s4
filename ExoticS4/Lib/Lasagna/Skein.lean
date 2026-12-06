/-
Lasagna algebras (functorial link homologies for links in the three-sphere, extended to
lasagna diagrams) and the skein lasagna module of an oriented smooth four-manifold.
-/
module

public import ExoticS4.Lib.Lasagna.Filling

/-!
# Lasagna algebras and the skein lasagna module

## The parameter

`LasagnaAlgebra k` is the structure the skein module is built from: MWW Definition 5.1
(sweeparound.tex l.1589-1627), "an algebra for the lasagna operad", in the collared encoding of
`ExoticS4.Lib.Lasagna.Filling`. It consists of

* a `k`-module `H ℓ` for each framed oriented link `ℓ` in `S³`;
* an evaluation `ev G : H ℓ` for each labelled lasagna diagram `G` of the four-ball with
  boundary link `ℓ` (`BallFilling H ℓ`), multilinear in the labels (`ev_update_add`,
  `ev_update_smul`: this is the homomorphism `⨂ᵢ L(Sᵢ, Lᵢ) → L(S, L)` of MWW);
* invariance under isotopy rel boundary (`ev_isotopic`, MWW's third item, and the part of the
  fourth for diffeomorphisms isotopic to the identity);
* the radial diagram evaluates to its label (`ev_radial`, MWW's fifth item);
* compatibility with gluing a diagram into an input ball (`ev_subst`, MWW's sixth item).

The one-input-ball part of this structure is a functorial link homology for links in `S³` and
link cobordisms in `S³ × I` up to isotopy rel boundary; since the sweep-around move is such an
isotopy (MWW Theorem 1.1 and Section 4.2), it includes the sweep-around property. The maps
induced by diffeomorphisms of `S³` are not separate data: the map of a diffeomorphism `g` is the
evaluation of its mapping cylinder, a radial surface whose input ball has the chart `g ∘ (r • ·)`.
MWW Theorem 5.2 states that Khovanov-Rozansky homology is a lasagna algebra, and that any
functorial invariant of links in `S³` satisfying monoidality and the sweep-around move extends to
one; that construction is the interface to `ExoticS4/Lib/Gl2`.

Here `H ℓ` is a plain `k`-module and reindexing transports the individual labels.
For the signed symmetry of F l.203–206, 1283, odd factors require Koszul transport in both
the isotopy and substitution relations. See `blueprint/spikes/U01.md` for the split trefoil test.

## The module

`Skein A W o c` is `S₀(W; L)` of MWW Definition 5.3 (l.1757-1768): the free `k`-module on the
lasagna fillings of `(W, o)` with boundary condition `c`, modulo

* multilinearity in the labels (MWW l.1747-1748),
* isotopy rel boundary (`Filling.Isotopic`),
* ball substitution: `F ∼ F'` when `F'` is obtained from `F` by replacing an input ball labelled
  `v` by a filling `G` of the ball with `A.ev G = v` (`Filling.IsSubst`).

Nothing is assumed beyond the definition: a zero lasagna algebra gives a zero module, so
detection statements have to be made for a specified algebra.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter

/-- **A lasagna algebra** over `k` (MWW Definition 5.1): a functorial link homology for framed
oriented links in `S³`, with its operations for lasagna diagrams. -/
structure LasagnaAlgebra (k : Type) [CommRing k] where
  /-- The link homology of a framed oriented link in `S³`. -/
  H : FramedLink → Type
  [addCommGroup : ∀ ℓ, AddCommGroup (H ℓ)]
  [module : ∀ ℓ, Module k (H ℓ)]
  /-- The evaluation of a labelled lasagna diagram. -/
  ev : ∀ {ℓ : FramedLink}, BallFilling H ℓ → H ℓ
  ev_update_add : ∀ {ℓ : FramedLink} (G : BallFilling H ℓ) (i : Fin G.n) (v w : H (G.link i)),
    ev (G.updateLabel i (v + w)) = ev (G.updateLabel i v) + ev (G.updateLabel i w)
  ev_update_smul : ∀ {ℓ : FramedLink} (G : BallFilling H ℓ) (i : Fin G.n) (a : k)
    (v : H (G.link i)), ev (G.updateLabel i (a • v)) = a • ev (G.updateLabel i v)
  ev_isotopic : ∀ {ℓ : FramedLink} (G G' : BallFilling H ℓ), G.Isotopic G' → ev G = ev G'
  ev_radial : ∀ {ℓ : FramedLink} (G : BallFilling H ℓ) (v : H ℓ), G.IsRadial v → ev G = v
  ev_subst : ∀ {ℓ : FramedLink} (G : BallFilling H ℓ) (i : Fin G.n)
    (G₀ : BallFilling H (G.link i)) (G' : BallFilling H ℓ), G₀.IsInUnitBall →
    G.IsSubst i G₀ G' → ev G₀ = G.label i → ev G' = ev G

attribute [instance] LasagnaAlgebra.addCommGroup LasagnaAlgebra.module

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)
  (W : Type) [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)

namespace Skein

/-- The relations of the skein lasagna module, in the free module on the fillings. -/
inductive Rel : (Filling A.H W o c →₀ k) → Prop
  | isotopic (F F' : Filling A.H W o c) (h : F.Isotopic F') :
      Rel (Finsupp.single F 1 - Finsupp.single F' 1)
  | subst (F : Filling A.H W o c) (i : Fin F.n) (G : BallFilling A.H (F.link i))
      (F' : Filling A.H W o c) (hG : G.IsInUnitBall) (h : F.IsSubst i G F')
      (hv : A.ev G = F.label i) : Rel (Finsupp.single F 1 - Finsupp.single F' 1)
  | add (F : Filling A.H W o c) (i : Fin F.n) (v w : A.H (F.link i)) :
      Rel (Finsupp.single (F.updateLabel i (v + w)) 1 - Finsupp.single (F.updateLabel i v) 1 -
        Finsupp.single (F.updateLabel i w) 1)
  | smul (F : Filling A.H W o c) (i : Fin F.n) (a : k) (v : A.H (F.link i)) :
      Rel (Finsupp.single (F.updateLabel i (a • v)) 1 -
        a • Finsupp.single (F.updateLabel i v) 1)

end Skein

/-- The submodule of relations of the skein lasagna module. -/
noncomputable def Skein.relSubmodule : Submodule k (Filling A.H W o c →₀ k) :=
  Submodule.span k {x | Skein.Rel A W o c x}

/-- **The skein lasagna module** `S₀(W; c)` of the oriented four-manifold `(W, o)` with boundary
condition `c`, built from the lasagna algebra `A` (MWW Definition 5.3). -/
def Skein : Type :=
  (Filling A.H W o c →₀ k) ⧸ Skein.relSubmodule A W o c

namespace Skein

noncomputable instance : AddCommGroup (Skein A W o c) :=
  inferInstanceAs (AddCommGroup ((Filling A.H W o c →₀ k) ⧸ relSubmodule A W o c))

noncomputable instance : Module k (Skein A W o c) :=
  inferInstanceAs (Module k ((Filling A.H W o c →₀ k) ⧸ relSubmodule A W o c))

variable {A W o c}

/-- The quotient map from the free module on the fillings. -/
noncomputable def of : (Filling A.H W o c →₀ k) →ₗ[k] Skein A W o c :=
  (relSubmodule A W o c).mkQ

theorem of_surjective : Function.Surjective (of (A := A) (W := W) (o := o) (c := c)) :=
  Submodule.mkQ_surjective _

theorem of_eq_zero {x : Filling A.H W o c →₀ k} (h : Rel A W o c x) : of x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

/-- The class of a lasagna filling. -/
noncomputable def mk (F : Filling A.H W o c) : Skein A W o c := of (Finsupp.single F 1)

/-- The classes of fillings span the skein module. -/
theorem span_range_mk :
    Submodule.span k (Set.range (mk (A := A) (W := W) (o := o) (c := c))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨x, rfl⟩ := of_surjective x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single F a =>
    have : of (Finsupp.single F a) = a • mk F := by
      rw [mk, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)

theorem mk_eq_of_rel {F F' : Filling A.H W o c}
    (h : Rel A W o c (Finsupp.single F 1 - Finsupp.single F' 1)) : mk F = mk F' := by
  have := of_eq_zero h
  rwa [map_sub, sub_eq_zero] at this

/-- Isotopic fillings have the same class. -/
theorem mk_eq_of_isotopic {F F' : Filling A.H W o c} (h : F.Isotopic F') : mk F = mk F' :=
  mk_eq_of_rel (.isotopic F F' h)

/-- Ball substitution does not change the class. -/
theorem mk_eq_of_isSubst {F : Filling A.H W o c} {i : Fin F.n} {G : BallFilling A.H (F.link i)}
    {F' : Filling A.H W o c} (hG : G.IsInUnitBall) (h : F.IsSubst i G F')
    (hv : A.ev G = F.label i) : mk F = mk F' :=
  mk_eq_of_rel (.subst F i G F' hG h hv)

/-- The class of a filling is additive in each label. -/
theorem mk_updateLabel_add (F : Filling A.H W o c) (i : Fin F.n) (v w : A.H (F.link i)) :
    mk (F.updateLabel i (v + w)) = mk (F.updateLabel i v) + mk (F.updateLabel i w) := by
  have := of_eq_zero (Rel.add F i v w)
  rwa [map_sub, map_sub, sub_sub, sub_eq_zero] at this

/-- The class of a filling is homogeneous in each label. -/
theorem mk_updateLabel_smul (F : Filling A.H W o c) (i : Fin F.n) (a : k)
    (v : A.H (F.link i)) : mk (F.updateLabel i (a • v)) = a • mk (F.updateLabel i v) := by
  have := of_eq_zero (Rel.smul F i a v)
  rwa [map_sub, map_smul, sub_eq_zero] at this

/-- A linear map out of the skein module: a function on fillings which respects the relations. -/
noncomputable def lift {M : Type} [AddCommGroup M] [Module k M] (φ : Filling A.H W o c → M)
    (h_iso : ∀ F F', F.Isotopic F' → φ F = φ F')
    (h_subst : ∀ (F : Filling A.H W o c) (i : Fin F.n) (G : BallFilling A.H (F.link i))
      (F' : Filling A.H W o c), G.IsInUnitBall → F.IsSubst i G F' → A.ev G = F.label i →
      φ F = φ F')
    (h_add : ∀ (F : Filling A.H W o c) (i : Fin F.n) (v w : A.H (F.link i)),
      φ (F.updateLabel i (v + w)) = φ (F.updateLabel i v) + φ (F.updateLabel i w))
    (h_smul : ∀ (F : Filling A.H W o c) (i : Fin F.n) (a : k) (v : A.H (F.link i)),
      φ (F.updateLabel i (a • v)) = a • φ (F.updateLabel i v)) :
    Skein A W o c →ₗ[k] M :=
  (relSubmodule A W o c).liftQ (Finsupp.lift M k _ φ) <| by
    rw [relSubmodule, Submodule.span_le]
    rintro x (⟨F, F', h⟩ | ⟨F, i, G, F', hG, h, hv⟩ | ⟨F, i, v, w⟩ | ⟨F, i, a, v⟩)
    all_goals
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.lift_apply,
        zero_smul, Finsupp.sum_single_index, one_smul]
    · rw [h_iso F F' h, sub_self]
    · rw [h_subst F i G F' hG h hv, sub_self]
    · rw [h_add F i v w]; abel
    · rw [h_smul F i a v, sub_self]

@[simp] theorem lift_mk {M : Type} [AddCommGroup M] [Module k M] (φ : Filling A.H W o c → M)
    (h_iso h_subst h_add h_smul) (F : Filling A.H W o c) :
    lift φ h_iso h_subst h_add h_smul (mk F) = φ F := by
  exact (Submodule.liftQ_apply _ _ _).trans (by simp)

end Skein

end ExoticS4
