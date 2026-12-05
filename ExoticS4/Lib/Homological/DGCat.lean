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

theorem barLayerIncl_eq (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L s).V) : barLayerIncl M L s x = barSumIncl M L s x := by
  exact lof_dec_irrel (N := fun s => (barLayer M L s).V) instDecidableEqNat
    (fun a b => Classical.propDecidable (a = b)) s x

/-- On the length-zero layer the total differential is the internal one. -/
theorem barTensor_d_layerIncl_zero (M : C.RightModule) (L : C.LeftModule)
    (x : (barLayer M L 0).V) :
    (barTensor M L).d (barLayerIncl M L 0 x) = barLayerIncl M L 0 ((barLayer M L 0).d x) := by
  rw [barLayerIncl_eq, barLayerIncl_eq]
  exact (congrArg₂ (· + ·) (barSum_d_incl M L 0 x) (barFaceTotal_incl_zero M L x)).trans
    (add_zero _)

/-- On a layer of positive length the total differential is the internal one plus the bar
faces. -/
theorem barTensor_d_layerIncl_succ (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L (s + 1)).V) :
    (barTensor M L).d (barLayerIncl M L (s + 1) x) =
      barLayerIncl M L (s + 1) ((barLayer M L (s + 1)).d x) +
        barLayerIncl M L s (barOuter M L s x) := by
  rw [barLayerIncl_eq, barLayerIncl_eq, barLayerIncl_eq]
  exact congrArg₂ (· + ·) (barSum_d_incl M L (s + 1) x) (barFaceTotal_incl_succ M L s x)

theorem barLayerIncl_mem (M : C.RightModule) (L : C.LeftModule) (s : ℕ) {h q : ℤ}
    {x : (barLayer M L s).V} (hx : x ∈ (barLayer M L s).deg h q) :
    barLayerIncl M L s x ∈ (barTensor M L).deg h q := by
  rw [barLayerIncl_eq]
  exact GComplex.sumIncl_mem (barLayer M L) s hx

/-- The inclusion of the length-zero layer `⨁_c M c ⊗ L c` into the bar construction. It is a
chain map because the bar faces vanish on length zero. -/
noncomputable def barZero (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barLayer M L 0) (barTensor M L) where
  f := barLayerIncl M L 0
  comm := LinearMap.ext fun x => (barTensor_d_layerIncl_zero M L x).symm
  deg_le := fun _ _ _ hx => barLayerIncl_mem M L 0 hx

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
  comm := by
    refine LinearMap.ext fun z => ?_
    change (barZero M L).f (GComplex.sumIncl (fun c => (M.obj c).tensor (barT L 0 c)) c
        (((M.obj c).tensor (L.obj c)).d z)) =
      (barTensor M L).d ((barZero M L).f
        (GComplex.sumIncl (fun c => (M.obj c).tensor (barT L 0 c)) c z))
    exact (congrArg (barZero M L).f
      (GComplex.sum_d_incl (fun c => (M.obj c).tensor (barT L 0 c)) c z).symm).trans
        ((barZero M L).comm_apply _)
  deg_le := fun h q z hz => (barZero M L).deg_le h q
    (GComplex.sumIncl_mem (fun c => (M.obj c).tensor (barT L 0 c)) c hz)

/-- Pairing with a fixed closed element `x ∈ L c` of bidegree `(0, 0)`:
the chain map `M c → M ⊗^L_C L`, `m ↦ m ⊗ x` in bar length zero. -/
noncomputable def barPairWith (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (x : (L.obj c).V) (_hx : (L.obj c).d x = 0) (_hdeg : x ∈ (L.obj c).deg 0 0) :
    GComplex.Hom (M.obj c) (barTensor M L) where
  f := (barPair M L c).f ∘ₗ (TensorProduct.mk k (M.obj c).V (L.obj c).V).flip x
  comm := by
    refine LinearMap.ext fun m => ?_
    have e : ((M.obj c).tensor (L.obj c)).d (m ⊗ₜ[k] x) =
        ((M.obj c).d m ⊗ₜ[k] x : (M.obj c).V ⊗[k] (L.obj c).V) := by
      rw [GComplex.tensor_d_tmul, _hx, TensorProduct.tmul_zero, add_zero]
    exact (congrArg (barPair M L c).f e).symm.trans ((barPair M L c).comm_apply (m ⊗ₜ[k] x))
  deg_le := fun h q _ hm => (barPair M L c).deg_le h q
    (GComplex.tmul_mem_tensorDeg _ _ hm _hdeg (add_zero h) (add_zero q))

/-- The class in `H(M ⊗^L_C L)` of the length-zero pairing `m ⊗ x` of a cocycle `m` with a
closed element `x` of bidegree `(0, 0)`. -/
noncomputable def barClass (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0)
    (hdeg : x ∈ (L.obj c).deg 0 0) : (barTensor M L).H :=
  (barPairWith M L c x hx hdeg).mapH ((M.obj c).cls m hm)

/-- Multiplication of a `k`-algebra as a chain map of complexes concentrated in bidegree
`(0, 0)`. -/
def ofAlgebraComp (A : Type) [Ring A] [Algebra k A] :
    GComplex.Hom ((GComplex.ofModule (k := k) A).tensor (GComplex.ofModule A))
      (GComplex.ofModule A) where
  f := LinearMap.mul' k A
  comm := by
    refine TensorProduct.ext' fun (x y : A) => ?_
    change LinearMap.mul' k A ((0 : A →ₗ[k] A) x ⊗ₜ[k] y +
        (LinearMap.id : A →ₗ[k] A) x ⊗ₜ[k] (0 : A →ₗ[k] A) y) =
      (0 : A →ₗ[k] A) (LinearMap.mul' k A (x ⊗ₜ[k] y))
    simp
  deg_le := fun h q z hz => by
    refine GComplex.tensorDeg_le (GComplex.ofModule A) (GComplex.ofModule A)
      (S := ((GComplex.ofModule (k := k) A).deg h q).comap (LinearMap.mul' k A))
      (fun a b (x y : A) hx hy => ?_) hz
    change LinearMap.mul' k A (x ⊗ₜ[k] y) ∈ (GComplex.ofModule (k := k) A).deg h q
    rw [LinearMap.mul'_apply]
    by_cases h1 : a = 0 ∧ b = 0
    · by_cases h2 : h - a = 0 ∧ q - b = 0
      · obtain ⟨rfl, rfl⟩ : h = 0 ∧ q = 0 := by omega
        exact GComplex.mem_ofModule_deg_zero A _
      · rw [GComplex.eq_zero_of_mem_ofModule_deg A h2 hy, mul_zero]
        exact zero_mem _
    · rw [GComplex.eq_zero_of_mem_ofModule_deg A h1 hx, zero_mul]
      exact zero_mem _

/-- A `k`-algebra as a dg category with one object, concentrated in bidegree `(0, 0)`. -/
def ofAlgebra (A : Type) [Ring A] [Algebra k A] : DGCat k where
  Obj := Unit
  Hom _ _ := GComplex.ofModule A
  comp _ _ _ := ofAlgebraComp A
  id _ := (1 : A)
  id_deg := fun _ => GComplex.mem_ofModule_deg_zero A _
  id_closed := fun _ => rfl
  id_comp := fun _ _ (f : A) => by
    change LinearMap.mul' k A ((1 : A) ⊗ₜ[k] f) = f
    simp
  comp_id := fun _ _ (f : A) => by
    change LinearMap.mul' k A (f ⊗ₜ[k] (1 : A)) = f
    simp
  assoc := fun _ _ _ _ (f g h : A) => by
    change LinearMap.mul' k A (LinearMap.mul' k A (h ⊗ₜ[k] g) ⊗ₜ[k] f) =
      LinearMap.mul' k A (h ⊗ₜ[k] LinearMap.mul' k A (g ⊗ₜ[k] f))
    simp [mul_assoc]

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
