module

public import ExoticS4.Lib.Homological.DGCat.BarLength

/-!
# Coherent direct-sum bars and maps

Restricted option (c) of `blueprint/astra-k5r.md`, F l.1372–1383, 2729–2756.
After the bar shifts, a coherent differential has components of degree `(1,0)`
which lower length; a coherent insertion has components of degree `(0,0)`.
We keep finite columns in a direct sum, rather than completing the chains.
The multilinear band operations, units and substitution laws producing those columns
are additional input; square-zero identities alone do not construct a geometric action.
-/

@[expose] public section

namespace ExoticS4.DGCat.CoherentBar

open DirectSum

variable {k : Type} [CommRing k]

/-- The direct-sum chain module of the shifted internal layers. -/
abbrev Chains (A : ℕ → GComplex k) := (GComplex.sum ℕ A).V

open Classical in
/-- Inclusion of a length layer. -/
noncomputable def incl (A : ℕ → GComplex k) (n : ℕ) : (A n).V →ₗ[k] Chains A :=
  show (A n).V →ₗ[k] (⨁ n : ℕ, (A n).V) from
    DirectSum.lof k ℕ (fun n => (A n).V) n

theorem incl_sumIncl (A : ℕ → GComplex k) (n : ℕ) (x : (A n).V) :
    incl A n x = GComplex.sumIncl A n x :=
  lof_dec_irrel (N := fun n => (A n).V) _ _ n x

/-- Projection to a length layer. -/
noncomputable def proj (A : ℕ → GComplex k) (n : ℕ) : Chains A →ₗ[k] (A n).V :=
  DirectSum.component k ℕ (fun n => (A n).V) n

@[simp] theorem proj_incl (A : ℕ → GComplex k) (n : ℕ) (x : (A n).V) :
    proj A n (incl A n x) = x :=
  DirectSum.component.lof_self (M := fun n => (A n).V) k n x

@[simp] theorem proj_incl_ne (A : ℕ → GComplex k) {n s : ℕ} (h : s ≠ n) (x : (A s).V) :
    proj A n (incl A s x) = 0 :=
  (DirectSum.component.of (M := fun n => (A n).V) k n s x).trans (dite_eq_right h)

/-- Extend finite columns by the coproduct universal property. -/
noncomputable def extend {A B : ℕ → GComplex k} (f : ∀ n, (A n).V →ₗ[k] Chains B) :
    Chains A →ₗ[k] Chains B :=
  DirectSum.toModule k ℕ (Chains B) f

@[simp] theorem extend_incl {A B : ℕ → GComplex k} (f : ∀ n, (A n).V →ₗ[k] Chains B)
    (n : ℕ) (x : (A n).V) : extend f (incl A n x) = f n x :=
  DirectSum.toModule_lof (R := k) (M := fun n => (A n).V) (φ := f) n x

/-- The finite filtration on the chain module. -/
noncomputable def length (A : ℕ → GComplex k) (n : ℕ) : Submodule k (Chains A) :=
  ⨆ s : ℕ, ⨆ (_ : s ≤ n), LinearMap.range (incl A s)

theorem length_le (A : ℕ → GComplex k) (n : ℕ) (S : Submodule k (Chains A))
    (h : ∀ s, s ≤ n → ∀ x, incl A s x ∈ S) : length A n ≤ S :=
  iSup₂_le fun s hs _ ⟨x, hx⟩ => hx ▸ h s hs x

theorem incl_mem_length (A : ℕ → GComplex k) {s n : ℕ} (hs : s ≤ n) (x : (A s).V) :
    incl A s x ∈ length A n :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, rfl⟩)

theorem length_mono (A : ℕ → GComplex k) : Monotone (length A) :=
  fun _ _ h => length_le A _ _ fun _s hs x => incl_mem_length A (hs.trans h) x

theorem reconstruct_layer (A : ℕ → GComplex k) (n s : ℕ) (hs : s ≤ n) (x : (A s).V) :
    ∑ m ∈ Finset.range (n + 1), incl A m (proj A m (incl A s x)) = incl A s x := by
  exact (Finset.sum_eq_single s
    (fun m _ hms => by simp only [proj_incl_ne A hms.symm, map_zero])
    (fun hsn => (hsn (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim)).trans
      (congrArg (incl A s) (proj_incl A s x))

/-- Reconstruct a bounded-length chain from its finitely many components. -/
theorem reconstruct (A : ℕ → GComplex k) (n : ℕ) {x : Chains A} (hx : x ∈ length A n) :
    ∑ m ∈ Finset.range (n + 1), incl A m (proj A m x) = x := by
  simpa only [LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
    (length_le A n (LinearMap.eqLocus
      (∑ m ∈ Finset.range (n + 1), incl A m ∘ₗ proj A m)
      (LinearMap.id : Chains A →ₗ[k] Chains A))
      (fun s hs y => by
        simpa only [LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
          reconstruct_layer A n s hs y) hx)

/-- Applying an extension to a bounded chain gives a finite sum of its columns. -/
theorem extend_on_length {A B : ℕ → GComplex k} (f : ∀ n, (A n).V →ₗ[k] Chains B)
    (n : ℕ) {x : Chains A} (hx : x ∈ length A n) :
    extend f x = ∑ m ∈ Finset.range (n + 1), f m (proj A m x) := by
  simpa only [map_sum, extend_incl] using congrArg (extend f) (reconstruct A n hx).symm

/-- A column-lowering map preserves every finite filtration piece. -/
theorem extend_preserves {A B : ℕ → GComplex k} (f : ∀ n, (A n).V →ₗ[k] Chains B)
    (hf : ∀ n x, f n x ∈ length B n) (n : ℕ) {x : Chains A} (hx : x ∈ length A n) :
    extend f x ∈ length B n :=
  length_le A n ((length B n).comap (extend f))
    (fun s hs y => by simpa only [Submodule.mem_comap, extend_incl] using
      (length_mono B hs (hf s y))) hx

/-- Assemble a lower triangular family of components into finite columns. -/
noncomputable def assemble {A B : ℕ → GComplex k}
    (a : ∀ n m, (A n).V →ₗ[k] (B m).V) (n : ℕ) : (A n).V →ₗ[k] Chains B :=
  ∑ m ∈ Finset.range (n + 1), incl B m ∘ₗ a n m

/-- Assembly recovers every supplied component, including the zero components above the diagonal. -/
theorem assemble_proj {A B : ℕ → GComplex k} (a : ∀ n m, (A n).V →ₗ[k] (B m).V)
    (ha : ∀ n m, n < m → a n m = 0) (n t : ℕ) (x : (A n).V) :
    proj B t (assemble a n x) = a n t x := by
  simpa only [assemble, LinearMap.sum_apply, LinearMap.comp_apply, map_sum] using
    ((Finset.sum_eq_single (s := Finset.range (n + 1))
      (f := fun m => proj B t (incl B m (a n m x))) t
      (fun m _ hmt => proj_incl_ne B hmt (a n m x))
      (fun ht => (proj_incl B t (a n t x)).trans
        (LinearMap.congr_fun (ha n t (Nat.lt_of_not_ge
          (fun h => ht (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))) x))).trans
      (proj_incl B t (a n t x)))

theorem assemble_lower {A B : ℕ → GComplex k} (a : ∀ n m, (A n).V →ₗ[k] (B m).V)
    (n : ℕ) (x : (A n).V) : assemble a n x ∈ length B n := by
  simpa only [assemble, LinearMap.sum_apply, LinearMap.comp_apply] using
    ((length B n).sum_mem (fun m hm => incl_mem_length B
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) (a n m x)))

/-- Coherent differential columns after all bar shifts. The square-zero condition is
`∑_m d_{m,t} d_{n,m} = 0` simultaneously in every output length `t`.
Here the columns are finite direct sums and `m` is the remaining length; in Astra's
notation the amount lowered is `r = n - m`. This data does not assert existence of
multilinear, unital band operations producing the columns. -/
structure Data (A : ℕ → GComplex k) where
  /-- All differential components on an input of length `n`. -/
  column : ∀ n, (A n).V →ₗ[k] Chains A
  /-- No component raises length. -/
  lower : ∀ n x, column n x ∈ length A n
  /-- The columns have degree `(1,0)`, after the bar shifts. -/
  degree : ∀ n h q x, x ∈ (A n).deg h q → column n x ∈ (GComplex.sum ℕ A).deg (h + 1) q
  /-- The length-preserving component is the specified internal differential. -/
  internal : ∀ n x, proj A n (column n x) = (A n).d x
  /-- All finite convolution square-zero identities, combined in the direct sum. -/
  square : ∀ n x, ∑ m ∈ Finset.range (n + 1), column m (proj A m (column n x)) = 0

namespace Data

variable {A : ℕ → GComplex k} (S : Data A)

/-- The coherent differential on the direct-sum totalization. -/
noncomputable def differential : Chains A →ₗ[k] Chains A := extend S.column

@[simp] theorem differential_incl (n : ℕ) (x : (A n).V) :
    S.differential (incl A n x) = S.column n x := extend_incl S.column n x

/-- The finite convolution equations imply an actual square-zero total differential. -/
theorem differential_sq : S.differential ∘ₗ S.differential = 0 := by
  refine DirectSum.linearMap_ext k (M := fun n => (A n).V) (fun n => LinearMap.ext fun x => ?_)
  change S.differential (S.differential (incl A n x)) = 0
  exact (congrArg S.differential (S.differential_incl n x)).trans
    ((extend_on_length S.column n (S.lower n x)).trans (S.square n x))

/-- The coherent bar is an actual bigraded complex with direct-sum chains. -/
noncomputable def complex : GComplex k where
  V := Chains A
  deg := (GComplex.sum ℕ A).deg
  d := S.differential
  sgn := (GComplex.sum ℕ A).sgn
  isInternal := (GComplex.sum ℕ A).isInternal
  d_sq := S.differential_sq
  d_deg h q x hx := GComplex.sum_deg_le (A := A)
    (S := ((GComplex.sum ℕ A).deg (h + 1) q).comap S.differential)
    (fun n y hy => by
      simpa only [Submodule.mem_comap, ← incl_sumIncl, differential_incl] using
        (S.degree n h q y hy)) hx
  sgn_deg := (GComplex.sum ℕ A).sgn_deg

/-- The component `d_{n,r}` lowering length by `r` (used for `r ≤ n`). -/
noncomputable def component (n r : ℕ) : (A n).V →ₗ[k] (A (n - r)).V :=
  proj A (n - r) ∘ₗ S.column n

/-- Matrix entry indexed by remaining length. This avoids dependent casts in the
convolution identities; `entry n (n-r)` is Astra's `d_{n,r}`. -/
noncomputable def entry (n m : ℕ) : (A n).V →ₗ[k] (A m).V := proj A m ∘ₗ S.column n

/-- The square-zero equations in each individual output length. -/
theorem square_entries (n t : ℕ) (x : (A n).V) :
    ∑ m ∈ Finset.range (n + 1), S.entry m t (S.entry n m x) = 0 := by
  simpa only [entry, LinearMap.comp_apply, map_sum, map_zero] using
    congrArg (proj A t) (S.square n x)

end Data

/-- Extending the columns of an existing linear map recovers that map. -/
theorem extend_columns {A B : ℕ → GComplex k} (φ : Chains A →ₗ[k] Chains B) :
    extend (fun n => φ ∘ₗ incl A n) = φ :=
  DirectSum.linearMap_ext k (M := fun n => (A n).V)
    (fun n => LinearMap.ext fun x => extend_incl (fun n => φ ∘ₗ incl A n) n x)

/-- The layer inclusion has degree `(0,0)`. -/
theorem incl_mem_deg (A : ℕ → GComplex k) (n : ℕ) {h q : ℤ} {x : (A n).V}
    (hx : x ∈ (A n).deg h q) : incl A n x ∈ (GComplex.sum ℕ A).deg h q :=
  (incl_sumIncl A n x).symm ▸ GComplex.sumIncl_mem A n hx

theorem assemble_degree {A B : ℕ → GComplex k} (a : ∀ n m, (A n).V →ₗ[k] (B m).V)
    (e : ℤ) (ha : ∀ n m h q x, x ∈ (A n).deg h q → a n m x ∈ (B m).deg (h + e) q)
    (n : ℕ) {h q : ℤ} {x : (A n).V} (hx : x ∈ (A n).deg h q) :
    assemble a n x ∈ (GComplex.sum ℕ B).deg (h + e) q := by
  simpa only [assemble, LinearMap.sum_apply, LinearMap.comp_apply] using
    (((GComplex.sum ℕ B).deg (h + e) q).sum_mem
      (fun m _ => incl_mem_deg B m (ha n m h q x hx)))

/-- Construct coherent bars from the components `d_{n,r}`, indexed here by remaining
length `m = n-r`. The supplied equations are precisely the finite convolution identities,
with all signs already incorporated in the shifted component maps. -/
noncomputable def Data.ofComponents {A : ℕ → GComplex k}
    (d : ∀ n m, (A n).V →ₗ[k] (A m).V)
    (habove : ∀ n m, n < m → d n m = 0)
    (hdeg : ∀ n m h q x, x ∈ (A n).deg h q → d n m x ∈ (A m).deg (h + 1) q)
    (hinternal : ∀ n, d n n = (A n).d)
    (hsquare : ∀ n t x, ∑ m ∈ Finset.range (n + 1), d m t (d n m x) = 0) : Data A where
  column := assemble d
  lower := assemble_lower d
  degree n _ _ _ hx := assemble_degree d 1 hdeg n hx
  internal n x := (assemble_proj d habove n n x).trans (LinearMap.congr_fun (hinternal n) x)
  square n x := by
    refine DirectSum.ext_component k (fun t => ?_)
    change proj A t (∑ m ∈ Finset.range (n + 1), assemble d m (proj A m (assemble d n x))) = proj A t 0
    simpa only [map_sum, assemble_proj d habove, map_zero] using hsquare n t x

/-- Coherent maps of bars. All higher components are retained in finite columns.
The last field is exactly the finite chain-map convolution identity, expressed
simultaneously in all output lengths. -/
structure Map {A B : ℕ → GComplex k} (S : Data A) (T : Data B) where
  /-- The degree-zero coherent map column on an input of length `n`. -/
  column : ∀ n, (A n).V →ₗ[k] Chains B
  /-- Higher components cannot raise length. -/
  lower : ∀ n x, column n x ∈ length B n
  /-- Each shifted component has bidegree `(0,0)`. -/
  degree : ∀ n h q x, x ∈ (A n).deg h q → column n x ∈ (GComplex.sum ℕ B).deg h q
  /-- `∑ d T = ∑ T d`, with finite sums on every input length. -/
  chain : ∀ n x,
    (∑ m ∈ Finset.range (n + 1), T.column m (proj B m (column n x))) =
      ∑ m ∈ Finset.range (n + 1), column m (proj A m (S.column n x))

namespace Map

variable {A B : ℕ → GComplex k} {S : Data A} {T : Data B} (f : Map S T)

theorem comm_on_layer (n : ℕ) (x : (A n).V) :
    extend f.column (S.differential (incl A n x)) =
      T.differential (extend f.column (incl A n x)) :=
  (congrArg (extend f.column) (S.differential_incl n x)).trans
    ((extend_on_length f.column n (S.lower n x)).trans
      ((f.chain n x).symm.trans
        ((extend_on_length T.column n (f.lower n x)).symm.trans
          (congrArg T.differential (extend_incl f.column n x).symm))))

/-- The finite convolution equations construct an actual chain map of coherent bars. -/
noncomputable def chainMap : GComplex.Hom S.complex T.complex where
  f := extend f.column
  comm := by
    refine DirectSum.linearMap_ext k (M := fun n => (A n).V) (fun n => LinearMap.ext fun x => ?_)
    change extend f.column (S.differential (incl A n x)) =
      T.differential (extend f.column (incl A n x))
    exact f.comm_on_layer n x
  deg_le h q x hx := GComplex.sum_deg_le (A := A)
    (S := ((GComplex.sum ℕ B).deg h q).comap (extend f.column))
    (fun n y hy => by
      simpa only [Submodule.mem_comap, ← incl_sumIncl, extend_incl] using
        (f.degree n h q y hy)) hx

/-- The component `T_{n,r}` lowering length by `r` (used for `r ≤ n`). -/
noncomputable def component (n r : ℕ) : (A n).V →ₗ[k] (B (n - r)).V :=
  proj B (n - r) ∘ₗ f.column n

/-- Every coherent map preserves the finite chain-length filtration. -/
theorem preserves_length (n : ℕ) {x : Chains A} (hx : x ∈ length A n) :
    f.chainMap.f x ∈ length B n := extend_preserves f.column f.lower n hx

/-- Package any filtered chain map as coherent columns. This constructor is also
used for identity and composition, so the resulting functoriality is actual chain-map
functoriality, including all higher components. -/
noncomputable def ofHom (φ : GComplex.Hom S.complex T.complex)
    (hφ : ∀ n x, x ∈ length A n → φ.f x ∈ length B n) : Map S T where
  column n := φ.f ∘ₗ incl A n
  lower n x := hφ n _ (incl_mem_length A le_rfl x)
  degree n h q x hx := φ.deg_le h q (incl_mem_deg A n hx)
  chain n x := by
    exact (extend_on_length T.column n (hφ n _ (incl_mem_length A le_rfl x))).symm.trans
      ((φ.comm_apply (incl A n x)).symm.trans
        ((congrArg φ.f (S.differential_incl n x)).trans
          ((congrArg (fun g : Chains A →ₗ[k] Chains B => g (S.column n x))
            (extend_columns φ.f)).symm.trans
            (extend_on_length (fun s => φ.f ∘ₗ incl A s) n (S.lower n x)))))

@[simp] theorem ofHom_chainMap_f (φ : GComplex.Hom S.complex T.complex)
    (hφ : ∀ n x, x ∈ length A n → φ.f x ∈ length B n) :
    (ofHom φ hφ).chainMap.f = φ.f := extend_columns φ.f

/-- Identity coherent map, retaining every internal layer. -/
noncomputable def id (S : Data A) : Map S S :=
  ofHom (GComplex.Hom.id S.complex) (fun _ _ hx => hx)

/-- Composition of coherent maps. Finite columns compose without completion. -/
noncomputable def comp {E : ℕ → GComplex k} {U : Data E} (g : Map T U) (f : Map S T) : Map S U :=
  ofHom (g.chainMap.comp f.chainMap)
    (fun n _ hx => g.preserves_length n (f.preserves_length n hx))

/-- The columns of a composite are the finite convolution of its components. -/
theorem comp_column {E : ℕ → GComplex k} {U : Data E} (g : Map T U) (f : Map S T)
    (n : ℕ) (x : (A n).V) :
    (g.comp f).column n x =
      ∑ m ∈ Finset.range (n + 1), g.column m (proj B m (f.column n x)) :=
  (congrArg (extend g.column) (extend_incl f.column n x)).trans
    (extend_on_length g.column n (f.lower n x))

@[simp] theorem id_column (S : Data A) (n : ℕ) (x : (A n).V) :
    (id S).column n x = incl A n x := rfl

/-- Composition on coherent bars induces the usual composition on cohomology. -/
theorem comp_mapH {E : ℕ → GComplex k} {U : Data E} (g : Map T U) (f : Map S T)
    (ξ : S.complex.H) :
    (g.comp f).chainMap.mapH ξ = g.chainMap.mapH (f.chainMap.mapH ξ) :=
  (GComplex.Hom.mapH_congr (fun x => LinearMap.congr_fun
    (ofHom_chainMap_f (g.chainMap.comp f.chainMap)
      (fun n _ hx => g.preserves_length n (f.preserves_length n hx))) x) ξ).trans
    (GComplex.Hom.mapH_comp g.chainMap f.chainMap ξ)

/-- Coherent-map entry indexed by remaining length. -/
noncomputable def entry (n m : ℕ) : (A n).V →ₗ[k] (B m).V := proj B m ∘ₗ f.column n

/-- Astra's chain-map equations `∑ d T = ∑ T d`, in each output length. -/
theorem chain_entries (n t : ℕ) (x : (A n).V) :
    (∑ m ∈ Finset.range (n + 1), T.entry m t (f.entry n m x)) =
      ∑ m ∈ Finset.range (n + 1), f.entry m t (S.entry n m x) := by
  simpa only [entry, Data.entry, LinearMap.comp_apply, map_sum] using
    congrArg (proj B t) (f.chain n x)

/-- Construct a coherent bar map from its degree-zero components and the chain-map
convolution equations. This permits arbitrarily many positive arities while each input
column stays finite. -/
noncomputable def ofComponents (a : ∀ n m, (A n).V →ₗ[k] (B m).V)
    (habove : ∀ n m, n < m → a n m = 0)
    (hdeg : ∀ n m h q x, x ∈ (A n).deg h q → a n m x ∈ (B m).deg h q)
    (hchain : ∀ n t x,
      (∑ m ∈ Finset.range (n + 1), T.entry m t (a n m x)) =
        ∑ m ∈ Finset.range (n + 1), a m t (S.entry n m x)) : Map S T where
  column := assemble a
  lower := assemble_lower a
  degree n h q x hx := by
    simpa only [add_zero] using assemble_degree a 0
      (fun n m h q x hx => by simpa only [add_zero] using hdeg n m h q x hx) n hx
  chain n x := by
    refine DirectSum.ext_component k (fun t => ?_)
    change proj B t (∑ m ∈ Finset.range (n + 1), T.column m (proj B m (assemble a n x))) =
      proj B t (∑ m ∈ Finset.range (n + 1), assemble a m (proj A m (S.column n x)))
    simpa only [map_sum, assemble_proj a habove, Data.entry, LinearMap.comp_apply] using hchain n t x

end Map

section StrictBar

variable {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

theorem length_barLayer (n : ℕ) : length (barLayer M L) n = barLength M L n := rfl

theorem incl_barLayer (n : ℕ) (x : (barLayer M L n).V) :
    incl (barLayer M L) n x = barLayerIncl M L n x := rfl

/-- The strict differential with its domain written in the common direct-sum module. -/
noncomputable def strictD : Chains (barLayer M L) →ₗ[k] Chains (barLayer M L) := (barTensor M L).d

theorem strictD_sq (x : Chains (barLayer M L)) : strictD M L (strictD M L x) = 0 :=
  (barTensor M L).d_d x

/-- The existing strict two-sided bar supplies coherent differential columns.
Its only nonzero components are the internal differential and the ordinary bar faces. -/
noncomputable def strict : Data (barLayer M L) where
  column n := strictD M L ∘ₗ incl (barLayer M L) n
  lower n x := barLayer_d_mem_length M L n x
  degree n h q x hx := (barTensor M L).d_deg h q _ (barLayerIncl_mem M L n hx)
  internal n x := barLayerProj_d_self M L n x
  square n x := by
    change (∑ m ∈ Finset.range (n + 1),
      strictD M L (incl (barLayer M L) m
        (proj (barLayer M L) m (strictD M L (incl (barLayer M L) n x))))) = 0
    rw [← map_sum]
    exact (congrArg (strictD M L)
      (reconstruct (barLayer M L) n (barLayer_d_mem_length M L n x))).trans
      (strictD_sq M L (incl (barLayer M L) n x))

theorem strict_differential : (strict M L).differential = strictD M L :=
  extend_columns (strictD M L)

variable {L' : C.LeftModule}

/-- Existing strict module-map functoriality, written on the common chain modules. -/
noncomputable def strictF (φ : L.Hom L') :
    Chains (barLayer M L) →ₗ[k] Chains (barLayer M L') := (barMap M φ).f

theorem strictF_incl (φ : L.Hom L') (n : ℕ) (x : (barLayer M L n).V) :
    strictF M L φ (incl (barLayer M L) n x) =
      incl (barLayer M L') n (mapLayer false M (fun c => (φ.app c).f) n x) :=
  barMapV_incl false M (fun c => (φ.app c).f) n x

theorem strictF_preserves (φ : L.Hom L') (n : ℕ) {x : Chains (barLayer M L)}
    (hx : x ∈ length (barLayer M L) n) : strictF M L φ x ∈ length (barLayer M L') n :=
  length_le (barLayer M L) n ((length (barLayer M L') n).comap (strictF M L φ))
    (fun s hs y => by simpa only [Submodule.mem_comap, strictF_incl] using
      (incl_mem_length (barLayer M L') hs (mapLayer false M (fun c => (φ.app c).f) s y))) hx

/-- A strict module map is a chain map between the coherent realizations of the strict bars. -/
noncomputable def strictHom (φ : L.Hom L') : GComplex.Hom (strict M L).complex (strict M L').complex where
  f := strictF M L φ
  comm :=
    (congrArg (fun d : Chains (barLayer M L) →ₗ[k] Chains (barLayer M L) => strictF M L φ ∘ₗ d)
      (strict_differential M L)).trans
      ((barMap M φ).comm.trans
        (congrArg (fun d : Chains (barLayer M L') →ₗ[k] Chains (barLayer M L') => d ∘ₗ strictF M L φ)
          (strict_differential M L').symm))
  deg_le := (barMap M φ).deg_le

/-- Embed strict module maps into the coherent map API, preserving the original bar map. -/
noncomputable def strictMap (φ : L.Hom L') : Map (strict M L) (strict M L') :=
  Map.ofHom (strictHom M L φ) (fun n _ hx => strictF_preserves M L φ n hx)

theorem strictMap_f (φ : L.Hom L') : (strictMap M L φ).chainMap.f = (barMap M φ).f :=
  Map.ofHom_chainMap_f (strictHom M L φ) (fun n _ hx => strictF_preserves M L φ n hx)

end StrictBar

/-- Chain-homotopic coherent data induce the same cohomology map.
The homotopy identity includes every higher component; equality on objects alone
would not provide this conclusion. -/
theorem homotopic_data_induce_same_mapH {A B : ℕ → GComplex k} {S : Data A} {T : Data B}
    (f g : Map S T) (H : S.complex.V →ₗ[k] T.complex.V)
    (hH : ∀ x, f.chainMap.f x - g.chainMap.f x =
      T.complex.d (H x) + H (S.complex.d x)) : f.chainMap.mapH = g.chainMap.mapH := by
  refine LinearMap.ext fun ξ => Quotient.inductionOn ξ (fun z => ?_)
  exact GComplex.cls_eq_of_sub_eq_d _ (f.chainMap.map_closed z.property)
    (g.chainMap.map_closed z.property) (H z) (by
      simpa only [show S.complex.d z = 0 from z.property, map_zero, add_zero] using (hH z).symm)

end ExoticS4.DGCat.CoherentBar
