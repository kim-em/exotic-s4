module

public import ExoticS4.Lib.Annular.MarkedFootSlide
public import ExoticS4.Lib.Annular.LiftedBandCorner
public import ExoticS4.Lib.Annular.MeridionalFoamFamilies
public import ExoticS4.Lib.Gl2.Tangle.CxNatural
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4
public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidWord

/-!
# The marked foot slide in a braid presentation

Each resolution has an incoming and an outgoing subdivision at the foot.
The two presentations retain the signed differentials of the given complex.
The closed comparison is the product relabelling of the adjacent arcs in
each resolution. F 1539–1545 transports the ends by braids. A removal followed
by insertion acts on the original cube only up to homotopy.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

local notation "OpenWeb" => FoamCat P k (B ⊕ Unit)

/-- Subdivide each resolution immediately before or after the marked foot.
Foams use the actual insertion and removal cylinders (F 822–825, 1439–1453). -/
def subdivideFoot (incoming : Bool) : OpenWeb ⥤ OpenWeb :=
  let site (Y : OpenWeb) :=
    if incoming then Y.web.next (Y.web.out (.inr ())) else Y.web.out (.inr ())
  let i (Y : OpenWeb) := Y.subdivisionIso (site Y)
  { obj Y := Y.subdivide (site Y)
    map {X Y} f := (i X).inv ≫ f ≫ (i Y).hom
    map_id _ := by simp
    map_comp _ _ := by simp }

instance (b : Bool) : (subdivideFoot (P := P) (k := k) (B := B) b).Additive where
  map_add := by intros; simp [subdivideFoot, Preadditive.comp_add, Preadditive.add_comp]

/-- The signed insertion in a single chosen chart closes the subdivision
cylinder; this construction never uses the cylinder between the charts
(F 817–825, 1248–1255). -/
def insertClosedFoot (incoming : Bool) : close ≅ (subdivideFoot incoming ⋙ close :
    OpenWeb ⥤ FoamCat P k B) :=
  NatIso.ofComponents (fun Y => close.mapIso (Y.subdivisionIso
    (if incoming then Y.web.next (Y.web.out (.inr ())) else Y.web.out (.inr ()))))
    (fun f => by simp [subdivideFoot])

/-- The two marked right adjoints of the same placement, using the signed
birth and saddle and the subdivisions of their own chart (F 817–825). -/
def footAdjunction (incoming : Bool) : place ⊣ (subdivideFoot incoming ⋙ close :
    OpenWeb ⥤ FoamCat P k B) :=
  adjunction.ofNatIsoRight (insertClosedFoot incoming)

/-- The literal mixed-counit equation for the two right adjoints. Its left
side evaluates to the single closed product relabelling, independently of either
adjunction (F 819–825, 1539–1544). -/
theorem closedFootSlide_eq_mate_counit (Y : OpenWeb) :
    closedFootSlide Y = (footAdjunction false).homEquiv _ Y
      ((footAdjunction true).counit.app Y) := by
  rw [← (footAdjunction true).homEquiv_symm_id, footAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_apply, footAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Equiv.apply_symm_apply, Category.id_comp]
  change closedFootSlide Y = close.map (Y.subdivisionIso _).inv ≫ close.map (Y.subdivisionIso _).hom
  rw [← Functor.map_comp]
  exact (close_openFootSlide Y).symm

/-- The independent closed cylinder commutes with every subdivided foam,
including each signed differential entry of a braid (F 843–852, 1539–1545). -/
def closedSlideNat : (subdivideFoot true ⋙ close) ⟶ (subdivideFoot false ⋙ close :
    OpenWeb ⥤ FoamCat P k B) where
  app Y := closedFootSlide Y
  naturality {X Y} f := by
    simp only [Functor.comp_map, ← close_openFootSlide, ← Functor.map_comp]
    exact congrArg close.map (by simp [subdivideFoot, openFootSlide, Category.assoc])

/-- The open evaluation removes and inserts the subdivision on each signed
resolution (F 817–825, 1539–1543). -/
def openSlideNat : subdivideFoot true ⟶ (subdivideFoot false : OpenWeb ⥤ OpenWeb) where
  app Y := (openFootSlide Y).hom
  naturality {X Y} f := by simp [subdivideFoot, openFootSlide, Category.assoc]

private theorem comp_slide_entry {A D : Type*} [Category A] [Preadditive A]
    [Category D] [Preadditive D] {F G : A ⥤ D} [F.Additive] [G.Additive]
    (s : F ⟶ G) {M : Mat_ D} (L : Cx A) (f : M ⟶ F.mapMat_.obj L.X) (i : M.ι) (j : L.X.ι) :
    (f ≫ ((Cx.mapNatTrans s).app L).f) i j = f i j ≫ s.app (L.X.X j) := by
  classical
  simp [Cx.mapNatTrans, Cx.natTransMatrix, Mat_.comp_apply, comp_dite]

/-- On the entire Hom matrix, the marked open evaluation followed by the mate is
the original mate followed by the independently evaluated closed cylinder. Taking
a quantum-shifted target permits every quantum degree (F 817–826, 843–852). -/
theorem footSlide_matrix (K : Cx (FoamCat P k B)) (L : Cx OpenWeb)
    (f : ((Cx.map place).obj K).X ⟶ ((Cx.map (subdivideFoot true)).obj L).X) :
    (matrixMate K ((Cx.map (subdivideFoot false)).obj L)).hom.f
        (f ≫ ((Cx.mapNatTrans openSlideNat).app L).f) =
      (matrixMate K ((Cx.map (subdivideFoot true)).obj L)).hom.f f ≫
        ((Cx.mapNatTrans closedSlideNat).app L).f := by
  funext i j
  rw [matrixMate_entry, comp_slide_entry]
  erw [comp_slide_entry closedSlideNat L ((matrixMate K _).hom.f f) i j, matrixMate_entry]
  change cup _ ≫ close.map (f i j ≫ (openFootSlide _).hom) =
    (cup _ ≫ close.map (f i j)) ≫ closedFootSlide _
  rw [Functor.map_comp, Category.assoc, close_openFootSlide]

/-- Apply the preceding calculation to the old counit, unbending the
representer's identity. The new mate is the sparse matrix of product
relabellings on the original cube (F 819–825, 1539–1544). -/
theorem footSlide_representer (L : Cx OpenWeb) :
    let O := (Cx.map (subdivideFoot true)).obj L
    let K := (Cx.map close).obj O
    (matrixMate K ((Cx.map (subdivideFoot false)).obj L)).hom.f
      ((matrixMate K O).inv.f (𝟙 K.X) ≫ ((Cx.mapNatTrans openSlideNat).app L).f) =
      ((Cx.mapNatTrans closedSlideNat).app L).f := by
  dsimp only
  rw [footSlide_matrix, (matrixMate _ _).right_inv, Category.id_comp]

/-- A presented exterior braid word, with its specified signed recuts and
RII removals, transports this same cylinder. This square compares chain maps
on the unreduced cube before taking homotopy (F 1346–1354, 1539–1545). -/
theorem footSlide_cancelDouble {I : Type} (reading : BraidWordReading P k I (B ⊕ Unit))
    (w : List (BraidLetter I)) :
    let e := (reading.cancelDouble w).equiv
    (Cx.map (subdivideFoot true ⋙ close)).map e.hom ≫ (Cx.mapNatTrans closedSlideNat).app _ =
      (Cx.mapNatTrans closedSlideNat).app _ ≫ (Cx.map (subdivideFoot false ⋙ close)).map e.hom :=
  (Cx.mapNatTrans closedSlideNat).naturality _

/-- Evaluate the product foot after transporting its framed ends to any presented
homotopy-equivalent complex, and transport the answer back. Contractible cube
summands may survive at the chain level (F 1272–1283, 1539–1545). -/
theorem footSlide_transport_ends {L M : Cx OpenWeb} (e : Cx.HEquiv L M) :
    let S := Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := B))
    Cx.Homotopic (((Cx.map (subdivideFoot true ⋙ close)).map e.hom ≫ S.app M) ≫
      (Cx.map (subdivideFoot false ⋙ close)).map e.inv) (S.app L) := by
  dsimp only
  rw [(Cx.mapNatTrans closedSlideNat).naturality e.hom, Category.assoc, ← Functor.map_comp]
  exact ((e.hom_inv.map (subdivideFoot false ⋙ close)).comp_right _).trans
    (.of_eq (by rw [(Cx.map (subdivideFoot false ⋙ close)).map_id, Category.comp_id]))

/-- A homotopy confined to singular degree on a nonempty marking space
detects the actual foam chain map by applying the quantum-zero Hom action
to the identity of its test complex (F 354–368, 819–826). -/
theorem eq_of_singular_foot_homotopy {X Y : TopCat.{0}} (x : X) (u v : X ⟶ Y)
    {K L : Cx (FoamCat P k B)} (f g : K ⟶ L)
    (H : Homotopy (MeridionalCut.placeFoamChains u (Cx.homSandwich (k := k) (𝟙 K) f) 0)
      (MeridionalCut.placeFoamChains v (Cx.homSandwich (k := k) (𝟙 K) g) 0)) : f = g := by
  have maps := LiftedBandCorner.coefficient_eq x H
  let i : (Cx.homComplex₀ (k := k) K K).deg 0 0 := ⟨𝟙 K.X, IsHomog.id⟩
  have h := congrArg (fun m => ((m.f 0).hom i).val) maps
  change (𝟙 K.X ≫ 𝟙 K.X) ≫ f.f = (𝟙 K.X ≫ 𝟙 K.X) ≫ g.f at h
  exact Cx.hom_ext (by simpa only [Category.id_comp] using h)

section Bigon

open ReidemeisterDiagram
set_option quotPrecheck false

local notation "bigonCx" => (antiparallelBigon (P := P) (k := k)).complex
local notation "L₂" => (Cx.map place).obj bigonCx
local notation "rii" => (Movie.MM4.antiparallel (P := P) (k := k)).map ReidemeisterEvent.map
local notation "loop₂" => (Cx.map place).map rii
local notation "F₀" => (subdivideFoot (P := P) (k := k) (B := Bool) true ⋙ close)
local notation "slide₂" => (Cx.mapNatTrans closedSlideNat).app L₂

/-- Append the actual RII removal and reinsertion on the spectator bigon
before taking the product foot around the cut. This evaluation uses precisely
the positive homotopy class of the foot cylinder (F 1272–1283, 1539–1545). -/
theorem bigon_slide_homotopic :
    Cx.Homotopic ((Cx.map F₀).map loop₂ ≫ slide₂) slide₂ := by
  have h := (((Movie.MM4.antiparallel_comparison (P := P) (k := k)).map place).map F₀).comp_left
    slide₂
  exact h.trans (.of_eq (by
    change (Cx.map F₀).map ((Cx.map place).map (𝟙 bigonCx)) ≫ slide₂ = _
    rw [(Cx.map place).map_id, (Cx.map F₀).map_id, Category.id_comp]))

private theorem bigon_zero_row (j : (bigonCx).X.ι) : (rii).f (false, false) j = 0 := by
  let remove := (ReidemeisterEvent.r2AntiparallelRemove (P := P) (k := k)).map
  have vanishes (t : (r2Strands (P := P) (k := k)).complex.X.ι) :
      remove.f (false, false) t = 0 := Classical.byContradiction fun h =>
    (by decide : (0 : ℤ) ≠ -1 + 0) (remove.deg (false, false) t h)
  change (remove.f ≫ _) (false, false) j = _
  simp only [Mat_.comp_apply, vanishes, Limits.zero_comp, Finset.sum_const_zero]

/-- A specific entry of the two representatives of the prescribed marking.
On the degree −1 vertex and the all-false colouring the route through the RII
removal has coefficient zero, while the direct product route has coefficient
one. The two chain maps are consequently distinct over a nonzero ring
(F 817–825, 1272–1283, 1539–1545). -/
theorem bigon_slide_coefficients :
    let i : (bigonCx).X.ι := (false, false)
    let σ : Option ((L₂).X.X i).E → Bool := fun _ => false
    ((((Cx.map F₀).map loop₂ ≫ slide₂).f i i).val σ σ = 0) ∧
      (((slide₂).f i i).val σ σ = 1) := by
  dsimp only
  constructor
  · have h (j : (bigonCx).X.ι) : ((Cx.map F₀).map loop₂).f (false, false) j = 0 := by
      change (F₀).map (place.map ((rii).f (false, false) j)) = _
      rw [bigon_zero_row, place.map_zero, Functor.map_zero]
    simp only [Cx.comp_f, Mat_.comp_apply, h, Limits.zero_comp, Finset.sum_const_zero]
    rfl
  · classical
    change ((Cx.natTransMatrix closedSlideNat (L₂).X (false, false) (false, false)).val _ _) = 1
    simp only [Cx.natTransMatrix, dite_true, eqToHom_refl]
    erw [(subdivideFoot false ⋙ close : FoamCat P k (Bool ⊕ Unit) ⥤ _).map_id, Category.comp_id]
    let Y := (L₂).X.X (false, false)
    exact Web.chi_pos (p := (close.obj (Y.subdivide (Y.web.next (Y.web.out (.inr ()))))).web.Adm
      (fun _ => false) ∧ _) ⟨fun _ _ => rfl, rfl⟩

/-- The signed RII detour has a positive foam homotopy, but the two placed
maps admit no homotopy in singular degree alone. This holds even for the
same spatial parametrization at both ends (F 354–368, 827–839, 1539–1545). -/
theorem bigon_slide_no_singular_homotopy [Nontrivial R] {X Y : TopCat.{0}}
    (x : X) (u v : X ⟶ Y) :
    ¬ Nonempty (Homotopy
      (MeridionalCut.placeFoamChains u
        (Cx.homSandwich (k := k) (𝟙 ((Cx.map F₀).obj L₂)) ((Cx.map F₀).map loop₂ ≫ slide₂)) 0)
      (MeridionalCut.placeFoamChains v
        (Cx.homSandwich (k := k) (𝟙 ((Cx.map F₀).obj L₂)) slide₂) 0)) := by
  rintro ⟨h⟩
  have eqv := eq_of_singular_foot_homotopy x u v _ _ h
  have atVertex := congrArg (fun f => (f.f (false, false) (false, false)).val
    (fun _ => false) (fun _ => false)) eqv
  obtain ⟨hz, ho⟩ := bigon_slide_coefficients (P := P) (k := k)
  exact zero_ne_one ((hz.symm.trans atVertex).trans ho)

end Bigon

end ExoticS4.Annular.RadialClosure
