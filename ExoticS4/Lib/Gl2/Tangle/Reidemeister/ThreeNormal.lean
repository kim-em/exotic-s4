/-
Common crossingless presentations for the reduced R3 complexes (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeResolution

/-!
# Normal presentations of the five surviving R3 resolutions

The surviving positive vertices are `001`, `100`, `101`, `110`, `111`. On the
other word their common matching order swaps the first two and the next two.
The arc subdivisions differ. This module constructs actual subdivision cylinders;
a permutation of the five term labels alone would not compare the foam complexes.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- The common order of the five surviving positive vertices. -/
def normalBits (leftWord : Bool) (i : Fin 5) : (Bool × Bool) × Bool :=
  if leftWord then ![((false, false), true), ((true, false), false),
    ((true, false), true), ((true, true), false), ((true, true), true)] i
  else ![((true, false), false), ((false, false), true),
    ((true, true), false), ((true, false), true), ((true, true), true)] i

/-- The nine-arc web at one of the five surviving vertices. -/
def normalResolution (leftWord : Bool) (i : Fin 5) : Web (Fin 3) Arcs :=
  let b := normalBits leftWord i
  resolution leftWord (!b.1.1) (!b.1.2) (!b.2)

/-- The common matching permutations after deleting subdivision arcs. -/
def normalWeb (i : Fin 5) : Web (Fin 3) (Fin 3) :=
  ⟨![swap (0 : Fin 3) 1 * swap 1 2, swap (1 : Fin 3) 2 * swap 0 1,
      swap (1 : Fin 3) 2, swap (0 : Fin 3) 2, 1] i,
    Function.Embedding.refl _⟩

/-- Six insertion sites, expressed using the original boundary arc labels. -/
def normalSites (leftWord : Bool) (i : Fin 5) : Fin 6 → Fin 3 :=
  if leftWord then ![![1, 1, 1, 1, 2, 2], ![0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 1, 2, 2], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 2, 2]] i
  else ![![0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 2, 2],
    ![0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 1, 2, 2]] i

/-- The finite arc types after successive insertions. -/
def NormalArcs : ℕ → Type
  | 0 => Fin 3
  | n + 1 => Option (NormalArcs n)

instance normalArcsFintype (n : ℕ) : Fintype (NormalArcs n) :=
  match n with
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | n + 1 => letI := normalArcsFintype n; inferInstanceAs (Fintype (Option (NormalArcs n)))

instance normalArcsDecidableEq (n : ℕ) : DecidableEq (NormalArcs n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | n + 1 => @Option.instDecidableEq (NormalArcs n) (normalArcsDecidableEq n)

/-- The retained label of an original boundary arc after `n` insertions. -/
def normalOld : (n : ℕ) → Fin 3 → NormalArcs n
  | 0, c => c
  | n + 1, c => some (normalOld n c)

/-- Build the specified subdivisions in order. Only the first six are used. -/
def normalStage (leftWord : Bool) (i : Fin 5) : (n : ℕ) → Web (Fin 3) (NormalArcs n)
  | 0 => normalWeb i
  | n + 1 => (normalStage leftWord i n).subdivide
      (normalOld n (normalSites leftWord i (Fin.ofNat 6 n)))

/-- Positions of the six new arcs, followed by the original three boundary arcs. -/
def normalCodeOf : NormalArcs 6 → Fin 9
  | none => 0
  | some none => 1
  | some (some none) => 2
  | some (some (some none)) => 3
  | some (some (some (some none))) => 4
  | some (some (some (some (some none)))) => 5
  | some (some (some (some (some (some c))))) => Fin.ofNat 9 (6 + c.val)

/-- The three layers of arc names in the concrete braid cube. -/
def normalArcName (j : Fin 9) : Arcs :=
  if j.val < 3 then .inl (.inl (Fin.ofNat 3 j.val))
  else if j.val < 6 then .inl (.inr (Fin.ofNat 3 j.val))
  else .inr (Fin.ofNat 3 j.val)

/-- The finite relabelling table, determined by the successor paths to each cut. -/
def normalCodes (leftWord : Bool) (i : Fin 5) : Fin 9 → Fin 9 :=
  if leftWord then ![![5, 7, 4, 2, 3, 6, 0, 1, 8], ![4, 2, 3, 6, 5, 7, 0, 1, 8],
    ![5, 7, 4, 2, 3, 6, 0, 1, 8], ![4, 7, 3, 6, 5, 2, 0, 1, 8], ![5, 2, 4, 7, 3, 6, 0, 1, 8]] i
  else ![![4, 7, 5, 6, 3, 2, 0, 1, 8], ![5, 6, 3, 2, 4, 7, 0, 1, 8],
    ![4, 7, 5, 2, 3, 6, 0, 1, 8], ![5, 6, 4, 7, 3, 2, 0, 1, 8], ![5, 2, 4, 7, 3, 6, 0, 1, 8]] i

/-- Name each of the nine subdivision arcs in the actual cube presentation. -/
def normalArcMap (leftWord : Bool) (i : Fin 5) : NormalArcs 6 → Arcs :=
  fun p => normalArcName (normalCodes leftWord i (normalCodeOf p))

/-- The listed arc names give a bijection, for both words and all five vertices. -/
theorem normalArcMap_bijective (leftWord : Bool) (i : Fin 5) :
    Function.Bijective (normalArcMap leftWord i) := by
  decide +revert

/-- The successor paths agree after relabelling the six inserted arcs. -/
theorem normalArcMap_next (leftWord : Bool) (i : Fin 5) (p : NormalArcs 6) :
    let b := normalBits leftWord i
    successor leftWord (!b.1.1) (!b.1.2) (!b.2) (normalArcMap leftWord i p) =
      normalArcMap leftWord i ((normalStage leftWord i 6).next p) := by
  decide +revert

/-- The relabelling preserves the three labelled cuts. -/
theorem normalArcMap_out (leftWord : Bool) (i : Fin 5) (c : Fin 3) :
    normalArcMap leftWord i ((normalStage leftWord i 6).out c) =
      if c = 2 then .inr c else .inl (.inl c) := by
  decide +revert

/-- The arc equivalence used by the normal subdivision cylinder. -/
def normalArcEquiv (leftWord : Bool) (i : Fin 5) : NormalArcs 6 ≃ Arcs :=
  Equiv.ofBijective (normalArcMap leftWord i) (normalArcMap_bijective leftWord i)

@[simp] theorem normalArcEquiv_apply (leftWord : Bool) (i : Fin 5) (p : NormalArcs 6) :
    normalArcEquiv leftWord i p = normalArcMap leftWord i p := rfl

/-- Each surviving web is the relabelled sixfold subdivision of its common matching. -/
theorem normal_resolution (leftWord : Bool) (i : Fin 5) :
    normalResolution leftWord i =
      (normalStage leftWord i 6).relabel (normalArcEquiv leftWord i) := by
  exact Web.ext (Equiv.ext fun p =>
    (resolution_next leftWord (!(normalBits leftWord i).1.1)
      (!(normalBits leftWord i).1.2) (!(normalBits leftWord i).2) p).trans
      (by simpa only [Web.relabel_next, ← normalArcEquiv_apply, Equiv.apply_symm_apply] using
        normalArcMap_next leftWord i ((normalArcEquiv leftWord i).symm p)))
    (Function.Embedding.ext fun c =>
      (resolution_out leftWord (!(normalBits leftWord i).1.1)
        (!(normalBits leftWord i).1.2) (!(normalBits leftWord i).2) c).trans
        (normalArcMap_out leftWord i c).symm)

/-- The common shifts of the five ordinary surviving terms. -/
def normalDegree : Fin 5 → ℤ := ![-2, -2, -1, -1, 0]

/-- Reordering the two pairs retains the crossing shifts. -/
theorem normalBits_degree (leftWord : Bool) (i : Fin 5) :
    let b := normalBits leftWord i
    (crossingDegree true b.1.1 + crossingDegree true b.1.2) + crossingDegree true b.2 =
      normalDegree i := by
  decide +revert

/-- The common order contains five different cube vertices. -/
theorem normalBits_injective (leftWord : Bool) : Function.Injective (normalBits leftWord) := by
  decide +revert

/-- The five labels exclude the three ordinary/circle vertices removed in the positive reduction. -/
theorem normalBits_avoids (leftWord : Bool) (i : Fin 5) :
    normalBits leftWord i ≠ ((false, false), false) ∧
      normalBits leftWord i ≠ ((false, true), false) ∧
      normalBits leftWord i ≠ ((false, true), true) := by
  decide +revert

/-- Complementing the vertex bits gives the opposite shifts in the negative cube. -/
theorem normalBits_negative_degree (leftWord : Bool) (i : Fin 5) :
    let b := normalBits leftWord i
    (crossingDegree false (!b.1.1) + crossingDegree false (!b.1.2)) +
      crossingDegree false (!b.2) = -normalDegree i := by
  decide +revert

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The explicit composite of the first `m` birth-saddle subdivision cylinders. -/
def normalStageIso (leftWord : Bool) (i : Fin 5) (n : ℤ) : (m : ℕ) →
    (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ≅
      (⟨NormalArcs m, normalStage leftWord i m, n⟩ : FoamCat P k (Fin 3))
  | 0 => Iso.refl _
  | m + 1 => normalStageIso leftWord i n m ≪≫
      FoamCat.subdivisionIso (⟨NormalArcs m, normalStage leftWord i m, n⟩ : FoamCat P k (Fin 3))
        (normalOld m (normalSites leftWord i (Fin.ofNat 6 m)))

/-- An actual degree-zero cylinder from each common matching to the corresponding
nine-arc surviving resolution. The inverse removes the same subdivisions. -/
def normalCylinder (leftWord : Bool) (i : Fin 5) (n : ℤ) :
    (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Arcs, normalResolution leftWord i, n⟩ : FoamCat P k (Fin 3)) :=
  normalStageIso leftWord i n 6 ≪≫
    (⟨NormalArcs 6, normalStage leftWord i 6, n⟩ : FoamCat P k (Fin 3)).relabelIso
      (normalArcEquiv leftWord i) ≪≫
    eqToIso (congrArg (fun W => (⟨Arcs, W, n⟩ : FoamCat P k (Fin 3)))
      (normal_resolution leftWord i).symm)

/-- The actual positive cube index of a term in the common five-term order. -/
def normalVertex (leftWord : Bool) (i : Fin 5) :
    (word (P := P) (k := k) leftWord true).complex.X.ι :=
  let b := normalBits leftWord i
  vertex leftWord true b.1.1 b.1.2 b.2

/-- The actual cube object has the stated nine-arc web and common quantum shift. -/
theorem normal_vertex_obj (leftWord : Bool) (i : Fin 5) :
    (word (P := P) (k := k) leftWord true).complex.X.X (normalVertex leftWord i) =
      (⟨Arcs, normalResolution leftWord i, normalDegree i⟩ : FoamCat P k (Fin 3)) :=
  (resolution_obj leftWord true (normalBits leftWord i).1.1
    (normalBits leftWord i).1.2 (normalBits leftWord i).2).trans
    (congrArg (fun n => (⟨Arcs, normalResolution leftWord i, n⟩ : FoamCat P k (Fin 3)))
      (normalBits_degree leftWord i))

/-- The common matching cylinder at the exact original positive cube object. -/
def normalVertexCylinder (leftWord : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ≅
      (word leftWord true).complex.X.X (normalVertex leftWord i) :=
  normalCylinder leftWord i (normalDegree i) ≪≫ (eqToIso (normal_vertex_obj leftWord i)).symm

/-- The corresponding surviving objects on the two words are explicitly isomorphic.
This is a termwise comparison; commutation with the reduced differential is not asserted. -/
def normalVertexComparison (i : Fin 5) :
    (word (P := P) (k := k) true true).complex.X.X (normalVertex true i) ≅
      (word false true).complex.X.X (normalVertex false i) :=
  (normalVertexCylinder true i).symm ≪≫ normalVertexCylinder false i

/-- The complementary actual vertex in the negative cube. -/
def negativeNormalVertex (leftWord : Bool) (i : Fin 5) :
    (word (P := P) (k := k) leftWord false).complex.X.ι :=
  let b := normalBits leftWord i
  vertex leftWord false (!b.1.1) (!b.1.2) (!b.2)

/-- The corresponding negative object has the same web and opposite shift. -/
theorem normal_negative_vertex_obj (leftWord : Bool) (i : Fin 5) :
    (word (P := P) (k := k) leftWord false).complex.X.X (negativeNormalVertex leftWord i) =
      (⟨Arcs, normalResolution leftWord i, -normalDegree i⟩ : FoamCat P k (Fin 3)) :=
  (resolution_obj leftWord false (!(normalBits leftWord i).1.1)
    (!(normalBits leftWord i).1.2) (!(normalBits leftWord i).2)).trans
    (congrArg (fun n => (⟨Arcs, normalResolution leftWord i, n⟩ : FoamCat P k (Fin 3)))
      (normalBits_negative_degree leftWord i))

/-- The same explicit subdivision cylinder at the exact negative cube object. -/
def negativeNormalVertexCylinder (leftWord : Bool) (i : Fin 5) :
    (⟨Fin 3, normalWeb i, -normalDegree i⟩ : FoamCat P k (Fin 3)) ≅
      (word leftWord false).complex.X.X (negativeNormalVertex leftWord i) :=
  normalCylinder leftWord i (-normalDegree i) ≪≫
    (eqToIso (normal_negative_vertex_obj leftWord i)).symm

/-- The five complementary negative objects also have explicit termwise comparisons.
No equation with a reduced differential is assumed here. -/
def negativeNormalVertexComparison (i : Fin 5) :
    (word (P := P) (k := k) true false).complex.X.X (negativeNormalVertex true i) ≅
      (word false false).complex.X.X (negativeNormalVertex false i) :=
  (negativeNormalVertexCylinder true i).symm ≪≫ negativeNormalVertexCylinder false i

end ExoticS4.Gl2.Tangle.ReidemeisterThree
