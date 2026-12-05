/-
Bigraded dg categories, their modules and the two-sided bar construction, as used for the
derived gluing of paper F (l.205-217) and of paper X (l.243-262).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarFaces

/-!
# dg categories, modules, and the derived tensor product

"Tensor products and coends of complexes and enriched categories are derived. We realize bar
constructions by direct sums, giving the term of simplicial degree `r` a homological shift `-r`"
(F l.214-216). "In length `s` the bar sums over all composable strings of `s` arrows, with
homological shift `-s`. Internal differentials, compositions and the two module actions give its
total differential" (X l.253-256).

`DGCat.barTensor M L` is that complex for a right module `M` and a left module `L`. A dg algebra
is a `DGCat` with one object, so the same definition gives `M ⊗^L_A L`.

Sign conventions. Write `σ = sgn` for the parity operator and `sa` for `a` regarded in the
shifted complex. On `sA^{⊗ s} ⊗ L` the bar face is
`β(sa ⊗ sb ⊗ ⋯) = (σa ∘ b) ⊗ ⋯ - σa ⊗ β(sb ⊗ ⋯)`, `β(sa ⊗ x) = a • x`, and on
`M ⊗ sA^{⊗ s} ⊗ L` the total differential is
`D(m ⊗ t) = dm ⊗ t + σm ⊗ (d t + β t) - ((σm) • a) ⊗ t'` for `t = sa ⊗ t'`.

The definitions of the faces, and the proof that `D ∘ D = 0` and that `D` has bidegree `(1, 0)`,
are in `ExoticS4.Lib.Homological.DGCat.BarFaces` (node `H.2` of `PLAN.md`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k}

/-- The derived tensor product `M ⊗^L_C L`, realized as the two-sided bar construction with
direct sums and homological shift `-s` in length `s` (F l.214-216; X l.253-258). -/
noncomputable def barTensor (M : C.RightModule) (L : C.LeftModule) : GComplex k where
  V := (barSum M L).V
  deg := (barSum M L).deg
  d := (barSum M L).d + barFaceTotal M L
  sgn := (barSum M L).sgn
  isInternal := (barSum M L).isInternal
  d_sq := barTotal_sq M L
  d_deg := barTotal_deg M L
  sgn_deg := (barSum M L).sgn_deg

open Classical in
/-- The inclusion of a layer into the total sum, as a linear map. -/
noncomputable def barLayerIncl (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barTensor M L).V :=
  show (barLayer M L s).V →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V) from
    DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s

/-- The inclusion of the length-zero layer `⨁_c M c ⊗ L c` into the bar construction. It is a
chain map because the bar faces vanish on length zero. -/
noncomputable def barZero (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barLayer M L 0) (barTensor M L) where
  f := barLayerIncl M L 0
  comm := sorry
  deg_le := sorry

open Classical in
/-- The inclusion of the summand at `c` into the length-zero layer. -/
noncomputable def barLayerZeroIncl (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    (M.obj c).V ⊗[k] (L.obj c).V →ₗ[k] (barLayer M L 0).V :=
  show (M.obj c).V ⊗[k] (L.obj c).V →ₗ[k] (⨁ c : C.Obj, (M.obj c).V ⊗[k] (L.obj c).V) from
    DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (L.obj c).V) c

/-- The length-zero pairing `M c ⊗ L c → M ⊗^L_C L` at an object `c`
("A transverse filling maps to the length-zero pairing at its actual cut tangle", F l.277). -/
noncomputable def barPair (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj c).tensor (L.obj c)) (barTensor M L) where
  f := (barZero M L).f ∘ₗ barLayerZeroIncl M L c
  comm := sorry
  deg_le := sorry

/-- Pairing with a fixed closed element `x ∈ L c` of bidegree `(0, 0)`:
the chain map `M c → M ⊗^L_C L`, `m ↦ m ⊗ x` in bar length zero. -/
noncomputable def barPairWith (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (x : (L.obj c).V) (_hx : (L.obj c).d x = 0) (_hdeg : x ∈ (L.obj c).deg 0 0) :
    GComplex.Hom (M.obj c) (barTensor M L) where
  f := (barPair M L c).f ∘ₗ (TensorProduct.mk k (M.obj c).V (L.obj c).V).flip x
  comm := sorry
  deg_le := sorry

/-- The class in `H(M ⊗^L_C L)` of the length-zero pairing `m ⊗ x` of a cocycle `m` with a
closed element `x` of bidegree `(0, 0)`. -/
noncomputable def barClass (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0)
    (hdeg : x ∈ (L.obj c).deg 0 0) : (barTensor M L).H :=
  (barPairWith M L c x hx hdeg).mapH ((M.obj c).cls m hm)

/-- A `k`-algebra as a dg category with one object, concentrated in bidegree `(0, 0)`. -/
def ofAlgebra (A : Type) [Ring A] [Algebra k A] : DGCat k where
  Obj := Unit
  Hom _ _ := GComplex.ofModule A
  comp _ _ _ :=
    { f := LinearMap.mul' k A
      comm := sorry
      deg_le := sorry }
  id _ := (1 : A)
  id_deg := sorry
  id_closed := sorry
  id_comp := sorry
  comp_id := sorry
  assoc := sorry

/-- Functoriality of the bar construction in the left variable. -/
theorem barTensor_mapLeft_exists (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M L'),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M L' c).f (m ⊗ₜ (φ.app c).f x) := by
  sorry

/-- Functoriality of the bar construction in the right variable. -/
theorem barTensor_mapRight_exists {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M' L),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M' L c).f ((φ.app c).f m ⊗ₜ x) := by
  sorry

end DGCat

end ExoticS4
