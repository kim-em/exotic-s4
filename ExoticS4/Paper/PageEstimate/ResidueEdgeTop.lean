import ExoticS4.Paper.PageEstimate.ResidueEdge

/-!
# The first Tor group at the top homological degree

`ResidueTorOne` tests the first Tor group against a residue module in bidegree `(-1, 0)`, and
`residueTorOne_of_nonpositive` needs the left module to have no chains in positive homological
degree. For the Hom modules (11.3) of paper X at a label crossing a node this hypothesis is
not available: a class of `δ = 0` sits in bidegree `(j, -j)` for the cube height `j` of the
state that carries it, and `j > 0` occurs (note `blueprint/spikes/X-page-trace-support.md`,
Section 3: `j = 4` for the label of highest weight four on the node of `C`).

The edge argument only uses an upper bound on the homological degree of the left module.

* `barLayer_deg_eq_bot_of_le`: if the right module and the dg category have no chains in
  `h > 0` and the left module has none in `h > n`, the layer of length `s` of the bar
  construction has no chains in `h > n - s`.
* `ResidueTorOneAt ε L h q`: the first Tor group against the residue module vanishes in
  total bidegree `(h, q)`. `ResidueTorOne ε L` is the case `(-1, 0)`.
* `residueTorOneAt_of_le`: if the left module has no chains in `h > n`, the residue-field
  test in bidegree `(n - 1, q)` implies `ResidueTorOneAt ε L (n - 1) q`. So at the top
  homological degree of the left module the first Tor group is an obstruction to the test,
  in every quantum degree.
-/

namespace ExoticS4.DGCat

open scoped TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

/-- The chain groups vanish above the specified homological degree. -/
def ChainHLE (A : GComplex k) (n : ℤ) : Prop :=
  ∀ h q, n < h → A.deg h q = ⊥

/-- Upper bounds on the homological degree of chains add under tensor products. -/
theorem ChainHLE.tensor {A B : GComplex k} {m n : ℤ}
    (ha : ChainHLE A m) (hb : ChainHLE B n) : ChainHLE (A.tensor B) (m + n) := by
  intro h q hh
  apply le_antisymm _ bot_le
  apply GComplex.tensorDeg_le A B
  intro i j u v hu hv
  by_cases hi : m < i
  · rw [ha i j hi, Submodule.mem_bot] at hu
    rw [hu, TensorProduct.zero_tmul]
    exact zero_mem _
  · rw [hb (h - i) (q - j) (by omega), Submodule.mem_bot] at hv
    rw [hv, TensorProduct.tmul_zero]
    exact zero_mem _

/-- A sum of complexes with a common upper bound on the homological degree has that bound. -/
theorem ChainHLE.sum {ι : Type} (A : ι → GComplex k) {n : ℤ}
    (ha : ∀ i, ChainHLE (A i) n) : ChainHLE (GComplex.sum ι A) n := by
  intro h q hh
  apply le_antisymm _ bot_le
  apply GComplex.sum_deg_le (A := A)
  intro i u hu
  rw [ha i h q hh, Submodule.mem_bot] at hu
  rw [hu, map_zero]
  exact zero_mem _

/-- The iterated bar tensor of length `s` is in `h ≤ n - s` when the left module is in
`h ≤ n` and the Hom complexes are in `h ≤ 0`. -/
theorem barT_chainHLE (L : C.LeftModule) {n : ℤ}
    (hL : ∀ c, ChainHLE (L.obj c) n) (hC : ∀ c d, ChainHLE (C.Hom c d) 0) :
    ∀ s c, ChainHLE (barT L s c) (n - (s : ℤ))
  | 0, c => by simpa only [barT, Nat.cast_zero, sub_zero] using hL c
  | s + 1, c => by
    intro h q hh
    apply ChainHLE.sum _ (n := -1 + (n - (s : ℤ))) _ h q (by push_cast at hh; omega)
    intro c'
    apply ChainHLE.tensor _ (barT_chainHLE L hL hC s c')
    exact fun i j hi => hC c' c (i + 1) j (by omega)

/-- **The layers of the bar construction under an upper bound on the left module.** If the
right module and the Hom complexes have no chains in positive homological degree and the left
module has none in `h > n`, the layer of length `s` has no chains in `h > n - s`. -/
theorem barLayer_deg_eq_bot_of_le (R : C.RightModule) (L : C.LeftModule) {n : ℤ}
    (hR : ∀ c h q, 0 < h → (R.obj c).deg h q = ⊥)
    (hL : ∀ c h q, n < h → (L.obj c).deg h q = ⊥)
    (hC : ∀ c d h q, 0 < h → (C.Hom c d).deg h q = ⊥)
    (s : ℕ) (h q : ℤ) (hs : n - (s : ℤ) < h) : (barLayer R L s).deg h q = ⊥ := by
  apply ChainHLE.sum _ (n := 0 + (n - (s : ℤ))) _ h q (by omega)
  exact fun c => ChainHLE.tensor (hR c) (barT_chainHLE L hL hC s c)

variable {κ : Type} [Ring κ] [Algebra k κ]

/-- **The first Tor group of `L` against a residue module vanishes in total bidegree
`(h, q)`**: every cycle of the first page of the bar-length filtration of `κ ⊗^L_C L`, of
length one and bidegree `(h, q)`, is a boundary. -/
def ResidueTorOneAt (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule) (h q : ℤ) : Prop :=
  ∀ ξ : barPageOneCycles ε.residueModule L 1,
    ξ.val ∈ (barLayer ε.residueModule L 1).Hdeg h q →
      barPageTwoClass ε.residueModule L 1 ξ = 0

/-- `ResidueTorOne` is the first Tor group in total bidegree `(-1, 0)`. -/
theorem residueTorOne_iff (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule) :
    ResidueTorOne ε L ↔ ResidueTorOneAt ε L (-1) 0 :=
  Iff.rfl

/-- **The first Tor group at the top homological degree is an obstruction to the
residue-field test.** If the dg category has no chains in positive homological degree, the
left module `L` has none in `h > n`, and `κ ⊗^L_C L` has no cohomology in bidegree
`(n - 1, q)`, then the first Tor group vanishes in bidegree `(n - 1, q)`. The layers of
length `s ≥ 3` are in `h ≤ n - 3`, so a primitive of bidegree `(n - 2, q)` has length at most
two. -/
theorem residueTorOneAt_of_le (hC : C.NonpositiveHomological) (L : C.LeftModule) {n : ℤ}
    (hL : ∀ c h q, n < h → (L.obj c).deg h q = ⊥) (ε : DGFunctor C (ofAlgebra κ)) (q : ℤ)
    (hT : (barTensor ε.residueModule L).Hdeg (n - 1) q = ⊥) :
    ResidueTorOneAt ε L (n - 1) q :=
  fun ξ hξ => barPageTwoClass_one_eq_zero ε.residueModule L
    (fun s hs => barLayer_deg_eq_bot_of_le ε.residueModule L
      (fun _ h q hh => eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).mpr
        (GComplex.eq_zero_of_mem_ofModule_deg κ (by omega) hx))
      hL hC s (n - 1 - 1) q (by omega)) hT ξ hξ

/-- The same with the whole residue-field test as hypothesis, on the line `δ = 0` of `L`:
for `q = -n` the total bidegree `(n - 1, -n)` has `δ = -1`. -/
theorem residueTorOneAt_of_cohGE (hC : C.NonpositiveHomological) (L : C.LeftModule) {n : ℤ}
    (hL : ∀ c h q, n < h → (L.obj c).deg h q = ⊥) (ε : DGFunctor C (ofAlgebra κ))
    (hT : (barTensor ε.residueModule L).CohGE 0) : ResidueTorOneAt ε L (n - 1) (-n) :=
  residueTorOneAt_of_le hC L hL ε (-n)
    (eq_bot_iff.mpr ((GComplex.Hdeg_le_Hδ _ (by ring)).trans_eq (hT (-1) (by norm_num))))

end ExoticS4.DGCat
