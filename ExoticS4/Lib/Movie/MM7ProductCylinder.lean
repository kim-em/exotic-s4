module

public import ExoticS4.Lib.Movie.MM7Endpoints
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Assembly
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Chain
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutRealization

/-!
# Stationary MM7 recuts on the actual arc

Read each pigment on the constant strips of the GM.1 scene (F 582–601,
1272–1283). A regular mark is carried to the same lifted point. BHPW (4.1),
lines 1136–1155, uses the same minimal cup at either end of a product, so
its two comparison foams cancel, even on a resolution with a red binding.
No crossing is reordered. The coefficient is therefore one precisely
when the source and target restrictions agree on all the open pieces.
The following checks use the geometric depth intervals first and then
compare the resulting matrix with the subdivision cylinders of #339.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.MM7Endpoints.ProductCylinder

open CategoryTheory Gl2.Tangle MovieTool MM7Recut FoamCat Web

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The regular intervals of the oriented branch cut at the four inner
tabs. Its two ends carry the same external label. -/
def refined (u : ℝ) : Bool ⊕ Bool :=
  if u < -1 / 4 ∨ 1 / 4 < u then .inl true
  else if u < -1 / 8 then .inl false
  else if u < 1 / 8 then .inr true else .inr false

/-- Before inserting the two cuts, the whole return has one pigment. -/
def coarse (u : ℝ) : Bool := decide (-1 / 4 ≤ u ∧ u ≤ 1 / 4)

/-- One actual mark in the interior of each ribbon. The external mark
precedes the outer underpass. -/
def mark : Bool ⊕ Bool → ℝ
  | .inl true => -1 / 2
  | .inl false => -3 / 16
  | .inr true => 0
  | .inr false => 3 / 16

theorem mark_label (b : Bool ⊕ Bool) : refined (mark b) = b := by
  rcases b with ((_ | _) | (_ | _)) <;> norm_num [refined, mark]

/-- The internal marks lie on the actual three subarcs of #368. -/
theorem internal_marks :
    mark (.inl false) ∈ returningSubarc (.inl false) ∧
    mark (.inr true) ∈ returningSubarc (.inr true) ∧
    mark (.inr false) ∈ returningSubarc (.inr false) := by
  norm_num [mark, returningSubarc, Set.mem_Icc]

/-- Evaluate labels along the actual stationary motion, which retains the
entire normal germ and depth at the added cuts. -/
theorem carried_depth (r : Recut) (t : unitInterval) (u : ℝ) :
    (Recut.path (t, r.source.scene.arc u)).2 = u :=
  congrArg Prod.snd (Recut.path_geometry r t u (r.source.scene.arc u)).1

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The bordered comparison of a product, valid with any chosen invertible
cup comparison. Its normalization is independent of the red disk gauge. -/
theorem product_comparison {A : Type*} [Category A] {X Y : A} (cup : X ≅ Y) :
    cup.hom ≫ 𝟙 Y ≫ cup.inv = 𝟙 X := by simp

/-- Direct readout of the first product cell from its input coloring and
the equality of the two pigment functions along the lifted arc. -/
def firstEntry (i : Bool) (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool)
    (carry : ℝ → ℝ := id) : R :=
  chi ((firstWeb i).Adm σ ∧ ∀ u : ℝ, σ (coarse u) = τ (refined (carry u)))

theorem same_first (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (∀ u : ℝ, σ (coarse u) = τ (refined u)) ↔ τ = extendReturning σ := by
  constructor
  · intro h
    funext b
    have hb := (h (mark b)).symm
    rw [mark_label] at hb
    rcases b with ((_ | _) | (_ | _)) <;>
      norm_num [coarse, mark, extendReturning] at hb ⊢ <;> exact hb
  · rintro rfl u
    unfold coarse refined
    split_ifs <;> simp_all [extendReturning] ; grind

/-- Both bigon presentations label the same open pieces in outer,inner
crossing order. The mirror tab assignments are those of nested_gluing and
bent_gluing. This test only reads the common depth, before imposing
equality of two state tables. -/
def bigonEntry (i j : Bool) (σ τ : Bool ⊕ Bool → Bool)
    (carry : ℝ → ℝ := id) : R :=
  chi ((Bent.resolution false i j).Adm σ ∧ ∀ u : ℝ, σ (refined u) = τ (refined (carry u)))

theorem same_bigon (σ τ : Bool ⊕ Bool → Bool) :
    (∀ u : ℝ, σ (refined u) = τ (refined u)) ↔ σ = τ :=
  ⟨fun h => funext fun b => by simpa only [mark_label] using h (mark b),
    fun h u => congrFun h _⟩


omit [Invertible (2 : R)] in
private theorem bigonEntry_projector (i j : Bool) :
    (fun σ τ => bigonEntry i j σ τ : Matrix _ _ R) = (Bent.resolution false i j).proj := by
  funext σ τ
  simp only [bigonEntry, id_eq, same_bigon]
  by_cases h : σ = τ
  · subst τ
    simp only [proj_apply_self, eq_self, and_true]
  · rw [proj_apply_ne _ h]
    simp [h, chi]

private theorem identify_matrix {E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web Unit E} {n : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k Unit) = ⟨E, W', n⟩) :
    (eqToHom h).val = W'.proj := by
  cases h
  rfl

/-- Promote independently computed scalar entries to a generated chain map.
The comparison witness is used only for the foam, degree and chain proofs;
the underlying matrix is the supplied entry function. -/
def ofEntries {C : Type} {K L : Cx (FoamCat P k C)}
    (entry : ∀ (i : K.X.ι) (j : L.X.ι), Matrix ((K.X.X i).E → Bool) ((L.X.X j).E → Bool) R)
    (witness : K ⟶ L)
    (h : ∀ i j, entry i j = (witness.f i j).val) : K ⟶ L :=
  let f : K.X ⟶ L.X := fun i j => ⟨entry i j, (h i j).symm ▸ (witness.f i j).property⟩
  let hf : f = witness.f := Mat_.hom_ext _ _ (fun i j => hom_ext (h i j))
  ⟨f, hf.symm ▸ witness.deg, hf.symm ▸ witness.comm⟩

theorem ofEntries_eq {C : Type} {K L : Cx (FoamCat P k C)}
    (entry : ∀ (i : K.X.ι) (j : L.X.ι), Matrix ((K.X.X i).E → Bool) ((L.X.X j).E → Bool) R)
    (witness : K ⟶ L) (h : ∀ i j, entry i j = (witness.f i j).val) :
    ofEntries entry witness h = witness :=
  Cx.hom_ext (Mat_.hom_ext _ _ (fun i j => hom_ext (h i j)))

/-- First curl before adding the two cuts. -/
abbrev firstSource := (ReidemeisterDiagram.positiveCurl (P := P) (k := k)).complex
/-- The returning arc after subdivision, with its raw quantum offset. -/
abbrev firstTarget := (shiftCx 1).obj (((secondExterior (P := P) (k := k)).plug
  ReidemeisterDiagram.negativeStrand).complex)
/-- The nested presentation of the two crossings. -/
abbrev bigonSource := ((secondExterior (P := P) (k := k)).plug
  ReidemeisterDiagram.negativeCurl).complex
/-- The antiparallel presentation on the same still. -/
abbrev bigonTarget := (Bent.bigon (P := P) (k := k) false false).complex

/-- Read the three regular return intervals if the crossing smoothing is
preserved. A mismatched smoothing has no product cylinder. -/
def firstBlockAlong (carry : ℝ → ℝ) : ∀ (i : (firstSource (P := P) (k := k)).X.ι)
    (j : (firstTarget (P := P) (k := k)).X.ι),
    Matrix (((firstSource (P := P) (k := k)).X.X i).E → Bool)
      (((firstTarget (P := P) (k := k)).X.X j).E → Bool) R
  | false, (false, ()) => fun σ τ => firstEntry false σ τ carry
  | true, (true, ()) => fun σ τ => firstEntry true σ τ carry
  | false, (true, ()) | true, (false, ()) => 0

/-- The stationary depth map gives the unshifted product entries. -/
abbrev firstBlock := firstBlockAlong (P := P) (k := k) id

private theorem on_vertex {C : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    (i : K.X.ι) : r.iso.hom.f i (r.vertex i) = (r.term i).iso.hom := r.matrix_vertex i

private theorem off_vertex {C : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    (i : K.X.ι) (j : L.X.ι) (h : r.vertex i ≠ j) : r.iso.hom.f i j = 0 :=
  dite_eq_right h

theorem firstBlock_eq (i : (firstSource (P := P) (k := k)).X.ι)
    (j : (firstTarget (P := P) (k := k)).X.ι) :
    firstBlock (P := P) (k := k) i j = ((e1 (P := P) (k := k)).iso.hom.f i j).val := by
  rcases i with _ | _ <;> rcases j with ⟨_ | _, ⟨⟩⟩
  · change _ = ((e1 (P := P) (k := k)).iso.hom.f false (e1.vertex false)).val
    rw [on_vertex]
    funext σ τ
    exact (Web.chi_congr (and_congr_right fun _ => same_first σ τ)).trans
      (e1Term_false_val (P := P) (k := k) σ τ).symm
  · rw [off_vertex (e1 (P := P) (k := k)) false (true, ()) (by intro h; cases h)]
    rfl
  · rw [off_vertex (e1 (P := P) (k := k)) true (false, ()) (by intro h; cases h)]
    rfl
  · change _ = ((e1 (P := P) (k := k)).iso.hom.f true (e1.vertex true)).val
    rw [on_vertex]
    funext σ τ
    exact (Web.chi_congr (and_congr_right fun _ => same_first σ τ)).trans
      (e1Term_true_val (P := P) (k := k) σ τ).symm

/-- Signed product on the two resolutions of the first curl. -/
def firstMap : firstSource (P := P) (k := k) ⟶ firstTarget :=
  ofEntries firstBlock e1.iso.hom firstBlock_eq

/-- In the bigon the two original crossing indices keep their order.
Compare strip colors at the four marks on each of the four resolutions. -/
def bigonBlockAlong (carry : ℝ → ℝ) : ∀ (i : (bigonSource (P := P) (k := k)).X.ι)
    (j : (bigonTarget (P := P) (k := k)).X.ι),
    Matrix (((bigonSource (P := P) (k := k)).X.X i).E → Bool)
      (((bigonTarget (P := P) (k := k)).X.X j).E → Bool) R
  | (false, false), (false, false) => fun σ τ => bigonEntry false false σ τ carry
  | (false, true), (false, true) => fun σ τ => bigonEntry false true σ τ carry
  | (true, false), (true, false) => fun σ τ => bigonEntry true false σ τ carry
  | (true, true), (true, true) => fun σ τ => bigonEntry true true σ τ carry
  | _, _ => 0

/-- The stationary depth map gives the unshifted product entries. -/
abbrev bigonBlock := bigonBlockAlong (P := P) (k := k) id

theorem bigonBlock_eq (v : (bigonSource (P := P) (k := k)).X.ι)
    (u : (bigonTarget (P := P) (k := k)).X.ι) :
    bigonBlock (P := P) (k := k) v u = ((e2 (P := P) (k := k)).iso.hom.f v u).val := by
  classical
  change Bool × Bool at v u
  by_cases h : v = u
  · subst u
    change _ = ((e2 (P := P) (k := k)).iso.hom.f v (e2.vertex v)).val
    rw [on_vertex]
    rcases v with ⟨i, j⟩
    cases i <;> cases j
    · exact (bigonEntry_projector false false).trans
        (identify_matrix (e2_vertex (P := P) (k := k) false false)).symm
    · exact (bigonEntry_projector false true).trans
        (identify_matrix (e2_vertex (P := P) (k := k) false true)).symm
    · exact (bigonEntry_projector true false).trans
        (identify_matrix (e2_vertex (P := P) (k := k) true false)).symm
    · exact (bigonEntry_projector true true).trans
        (identify_matrix (e2_vertex (P := P) (k := k) true true)).symm
  · rw [off_vertex (e2 (P := P) (k := k)) v u h]
    rcases v with ⟨_ | _, _ | _⟩ <;> rcases u with ⟨_ | _, _ | _⟩ <;>
      first | exact (h rfl).elim | rfl

/-- Signed product of the constant completed foams for the common bigon. -/
def bigonMap : bigonSource (P := P) (k := k) ⟶ bigonTarget :=
  ofEntries bigonBlock e2.iso.hom bigonBlock_eq

end ExoticS4.Movie.MM7Endpoints.ProductCylinder
