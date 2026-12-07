import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Monodromy for rigid families of local solutions

A family of "local solutions" `Sol V F` (an open set `V` and a function `F : X → ℂ`) that is
stable under shrinking, satisfies the identity theorem on preconnected sets, and whose germs
extend over any preconnected set carrying one solution, glues to a global solution on every
simply connected, locally path connected open subset.

The proof builds the étale space of solution germs, shows that its projection is a covering
map over the given open set, and lifts the inclusion using Mathlib's lifting theorem.
-/

open Set Filter Topology

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A rigid family of local solutions on `X`. -/
structure LocalSolutions (X : Type*) [TopologicalSpace X] where
  /-- `Sol V F`: `F` is a solution on the open set `V`. -/
  Sol : Set X → (X → ℂ) → Prop
  isOpen : ∀ {V F}, Sol V F → IsOpen V
  mono : ∀ {V W F}, Sol V F → IsOpen W → W ⊆ V → Sol W F
  /-- A solution germ at a point of a preconnected set carrying a solution extends over it. -/
  extend : ∀ {V F W F'} {y : X}, Sol V F → IsPreconnected V → Sol W F' → y ∈ V → y ∈ W →
    ∃ F'', Sol V F'' ∧ F'' =ᶠ[𝓝 y] F'
  /-- Identity theorem for solutions on preconnected sets. -/
  ident : ∀ {V F F'}, Sol V F → Sol V F' → IsPreconnected V → ∀ {x : X}, x ∈ V →
    F =ᶠ[𝓝 x] F' → EqOn F F' V

namespace LocalSolutions

variable {X : Type*} [TopologicalSpace X] (L : LocalSolutions X) (Y : Set X)

/-- The étale space of solution germs over `Y`. -/
def Etale : Type _ :=
  {q : Σ y : X, Germ (𝓝 y) ℂ // q.1 ∈ Y ∧
    ∃ V F, L.Sol V F ∧ q.1 ∈ V ∧ V ⊆ Y ∧ q.2 = (F : Germ (𝓝 q.1) ℂ)}

variable {L Y}

/-- The sheet of a solution `F` over `V`. -/
def sheet (V : Set X) (F : X → ℂ) : Set (L.Etale Y) :=
  {q | q.1.1 ∈ V ∧ q.1.2 = (F : Germ (𝓝 q.1.1) ℂ)}

variable (L Y) in
/-- Basic open sets: sheets of solutions over preconnected opens inside `Y`. -/
def basicSets : Set (Set (L.Etale Y)) :=
  {S | ∃ V F, L.Sol V F ∧ IsPreconnected V ∧ V ⊆ Y ∧ S = sheet V F}

scoped instance : TopologicalSpace (L.Etale Y) :=
  TopologicalSpace.generateFrom (basicSets L Y)

/-- The projection to `X`. -/
def proj (q : L.Etale Y) : X := q.1.1

theorem isOpen_of_mem_basicSets {S : Set (L.Etale Y)} (hS : S ∈ basicSets L Y) : IsOpen S :=
  TopologicalSpace.isOpen_generateFrom_of_mem hS

theorem isOpen_eventuallyEq {F G : X → ℂ} : IsOpen {x : X | F =ᶠ[𝓝 x] G} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact eventually_eventuallyEq_nhds.mpr hx

variable [LocallyConnectedSpace X]

theorem isTopologicalBasis_basicSets :
    TopologicalSpace.IsTopologicalBasis (basicSets L Y) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro S₁ ⟨V₁, F₁, hF₁, -, hV₁Y, rfl⟩ S₂ ⟨V₂, F₂, hF₂, -, hV₂Y, rfl⟩
      q ⟨⟨hy₁, hg₁⟩, ⟨hy₂, hg₂⟩⟩
    have hev : F₁ =ᶠ[𝓝 q.1.1] F₂ := Filter.Germ.coe_eq.mp (hg₁.symm.trans hg₂)
    set W := connectedComponentIn (V₁ ∩ V₂ ∩ {x : X | F₁ =ᶠ[𝓝 x] F₂}) q.1.1 with hW
    have hWsub : W ⊆ V₁ ∩ V₂ ∩ {x : X | F₁ =ᶠ[𝓝 x] F₂} := connectedComponentIn_subset _ _
    have hWo : IsOpen W :=
      (((L.isOpen hF₁).inter (L.isOpen hF₂)).inter isOpen_eventuallyEq).connectedComponentIn
    have hqW : q.1.1 ∈ W := mem_connectedComponentIn ⟨⟨hy₁, hy₂⟩, hev⟩
    refine ⟨sheet W F₁, ⟨W, F₁, L.mono hF₁ hWo fun z hz ↦ (hWsub hz).1.1,
      isPreconnected_connectedComponentIn, fun z hz ↦ hV₁Y (hWsub hz).1.1, rfl⟩,
      ⟨hqW, hg₁⟩, ?_⟩
    rintro p ⟨hpW, hpF⟩
    have hp12 := hWsub hpW
    refine ⟨⟨hp12.1.1, hpF⟩, hp12.1.2, ?_⟩
    rw [hpF]
    exact Filter.Germ.coe_eq.mpr hp12.2
  · rw [sUnion_eq_univ_iff]
    intro q
    obtain ⟨hqY, V, F, hF, hqV, hVY, hgerm⟩ := q.2
    set W := connectedComponentIn V q.1.1
    have hWsub : W ⊆ V := connectedComponentIn_subset _ _
    exact ⟨sheet W F, ⟨W, F, L.mono hF (L.isOpen hF).connectedComponentIn hWsub,
      isPreconnected_connectedComponentIn, hWsub.trans hVY, rfl⟩,
      mem_connectedComponentIn hqV, hgerm⟩

theorem continuous_proj : Continuous (proj (L := L) (Y := Y)) := by
  rw [continuous_def]
  intro O hO
  rw [(isTopologicalBasis_basicSets (L := L) (Y := Y)).isOpen_iff]
  intro q hq
  obtain ⟨hqY, V, F, hF, hqV, hVY, hgerm⟩ := q.2
  have hsub : connectedComponentIn (V ∩ O) q.1.1 ⊆ V ∩ O := connectedComponentIn_subset _ _
  refine ⟨sheet (connectedComponentIn (V ∩ O) q.1.1) F,
    ⟨_, F, L.mono hF ((L.isOpen hF).inter hO).connectedComponentIn fun z hz ↦ (hsub hz).1,
      isPreconnected_connectedComponentIn, fun z hz ↦ hVY (hsub hz).1, rfl⟩,
    ⟨mem_connectedComponentIn ⟨hqV, hq⟩, hgerm⟩, ?_⟩
  rintro p ⟨hpW, _⟩
  exact (hsub hpW).2

theorem isOpenMap_proj : IsOpenMap (proj (L := L) (Y := Y)) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨q, hqO, rfl⟩
  obtain ⟨S, hSb, hqS, hSO⟩ :=
    (isTopologicalBasis_basicSets (L := L) (Y := Y)).isOpen_iff.mp hO q hqO
  obtain ⟨V, F, hF, -, hVY, rfl⟩ := hSb
  have himg : V ⊆ proj (L := L) (Y := Y) '' O := fun z hz ↦
    ⟨⟨⟨z, (F : Germ (𝓝 z) ℂ)⟩, hVY hz, V, F, hF, hz, hVY, rfl⟩, hSO ⟨hz, rfl⟩, rfl⟩
  exact Filter.mem_of_superset ((L.isOpen hF).mem_nhds hqS.1) himg

omit [LocallyConnectedSpace X] in
theorem injOn_proj_sheet {V : Set X} {F : X → ℂ} :
    InjOn (proj (L := L) (Y := Y)) (sheet V F) := by
  rintro ⟨⟨y, γ⟩, hq⟩ hmem ⟨⟨y', γ'⟩, hq'⟩ hmem' h
  have hyy : y = y' := h
  subst hyy
  obtain ⟨-, hγ⟩ := hmem
  obtain ⟨-, hγ'⟩ := hmem'
  simp only at hγ hγ'
  subst hγ
  subst hγ'
  rfl

/-- Evaluation of a germ at its base point. -/
def germEval {y : X} (γ : Germ (𝓝 y) ℂ) : ℂ :=
  γ.liftOn (fun f ↦ f y) fun _ _ h ↦ h.self_of_nhds

omit [LocallyConnectedSpace X] in
@[simp] theorem germEval_coe {y : X} (F : X → ℂ) : germEval (F : Germ (𝓝 y) ℂ) = F y := rfl

/-- The point of the étale space given by the germ of a solution. -/
def germPt {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y) {y : X} (hy : y ∈ V) :
    L.Etale Y :=
  ⟨⟨y, (F : Germ (𝓝 y) ℂ)⟩, hVY hy, V, F, hF, hy, hVY, rfl⟩

omit [LocallyConnectedSpace X] in
@[simp] theorem proj_germPt {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y) {y : X}
    (hy : y ∈ V) : proj (germPt hF hVY hy) = y := rfl

omit [LocallyConnectedSpace X] in
theorem germPt_mem_sheet {V W : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y) {y : X}
    (hy : y ∈ V) (hyW : y ∈ W) : germPt hF hVY hy ∈ sheet W F := ⟨hyW, rfl⟩

omit [LocallyConnectedSpace X] in
/-- Every point of a sheet over `V` of a solution on `V` is the point given by its germ. -/
theorem eq_germPt_of_mem_sheet {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y)
    {q : L.Etale Y} (hq : q ∈ sheet V F) : q = germPt hF hVY hq.1 := by
  obtain ⟨⟨y, γ⟩, hqq⟩ := q
  obtain ⟨hyV, hγ⟩ := hq
  simp only at hγ
  subst hγ
  rfl

/-- The section of a solution over its domain is continuous. -/
theorem continuous_germPt {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y) :
    Continuous fun y : V ↦ germPt hF hVY y.2 := by
  rw [(isTopologicalBasis_basicSets (L := L) (Y := Y)).continuous_iff]
  rintro S ⟨W, G, hG, -, hWY, rfl⟩
  have : (fun y : V ↦ germPt hF hVY y.2) ⁻¹' sheet W G =
      ((↑) : V → X) ⁻¹' (W ∩ {x : X | F =ᶠ[𝓝 x] G}) := by
    ext y
    simp only [mem_preimage, sheet, germPt, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hyW, hγ⟩
      exact ⟨hyW, Filter.Germ.coe_eq.mp hγ⟩
    · rintro ⟨hyW, hev⟩
      exact ⟨hyW, Filter.Germ.coe_eq.mpr hev⟩
  rw [this]
  exact ((L.isOpen hG).inter isOpen_eventuallyEq).preimage continuous_subtype_val

/-- The image of an open subset of `V` under the section of a solution on `V` is open. -/
theorem isOpen_image_germPt {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hVY : V ⊆ Y)
    {O : Set V} (hO : IsOpen O) :
    IsOpen ((fun y : V ↦ germPt hF hVY y.2) '' O) := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  have himg : (fun y : V ↦ germPt hF hVY y.2) '' ((↑) ⁻¹' O') = sheet (V ∩ O') F := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.2, hy⟩, rfl⟩
    · rintro hq
      refine ⟨⟨q.1.1, hq.1.1⟩, hq.1.2, ?_⟩
      exact (eq_germPt_of_mem_sheet (L.mono hF ((L.isOpen hF).inter hO') inter_subset_left)
        (inter_subset_left.trans hVY) hq).symm
  rw [himg, (isTopologicalBasis_basicSets (L := L) (Y := Y)).isOpen_iff]
  intro q hq
  have hVO : IsOpen (V ∩ O') := (L.isOpen hF).inter hO'
  set W := connectedComponentIn (V ∩ O') q.1.1
  have hWsub : W ⊆ V ∩ O' := connectedComponentIn_subset _ _
  refine ⟨sheet W F, ⟨W, F, L.mono hF hVO.connectedComponentIn fun z hz ↦ (hWsub hz).1,
    isPreconnected_connectedComponentIn, fun z hz ↦ hVY (hWsub hz).1, rfl⟩,
    ⟨mem_connectedComponentIn hq.1, hq.2⟩, ?_⟩
  rintro p ⟨hpW, hpF⟩
  exact ⟨hWsub hpW, hpF⟩

/-- Every point of the étale space lies in a basic sheet. -/
theorem exists_basic_sheet_mem (q : L.Etale Y) :
    ∃ V F, L.Sol V F ∧ IsPreconnected V ∧ V ⊆ Y ∧ q ∈ sheet V F := by
  obtain ⟨hqY, V, F, hF, hqV, hVY, hgerm⟩ := q.2
  exact ⟨connectedComponentIn V q.1.1, F,
    L.mono hF (L.isOpen hF).connectedComponentIn (connectedComponentIn_subset _ _),
    isPreconnected_connectedComponentIn, (connectedComponentIn_subset _ _).trans hVY,
    mem_connectedComponentIn hqV, hgerm⟩

/-- The fibres of the projection are discrete. -/
theorem discreteTopology_fiber (x : X) :
    DiscreteTopology (proj (L := L) (Y := Y) ⁻¹' {x}) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro i
  obtain ⟨V, F, hF, hVc, hVY, hiS⟩ := exists_basic_sheet_mem i.1
  have hS : IsOpen (sheet (L := L) (Y := Y) V F) :=
    isOpen_of_mem_basicSets ⟨V, F, hF, hVc, hVY, rfl⟩
  refine ⟨_, hS, ?_⟩
  ext j
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hj
    apply Subtype.ext
    exact injOn_proj_sheet hj hiS (j.2.trans i.2.symm)
  · rintro rfl
    exact hiS

omit [LocallyConnectedSpace X] in
/-- Sheets of functions agreeing on an open set coincide. -/
theorem sheet_congr {V : Set X} {F F' : X → ℂ} (hV : IsOpen V) (h : EqOn F F' V) :
    sheet (L := L) (Y := Y) V F = sheet V F' := by
  ext q
  simp only [sheet, mem_ofPred_eq]
  constructor
  · rintro ⟨hqV, hq⟩
    refine ⟨hqV, hq.trans (Filter.Germ.coe_eq.mpr ?_)⟩
    filter_upwards [hV.mem_nhds hqV] with z hz
    exact h hz
  · rintro ⟨hqV, hq⟩
    refine ⟨hqV, hq.trans (Filter.Germ.coe_eq.mpr ?_)⟩
    filter_upwards [hV.mem_nhds hqV] with z hz
    exact (h hz).symm

omit [LocallyConnectedSpace X] in
/-- Choice of a solution on `V` extending the germ of a point of the étale space. -/
theorem exists_extend_point {V : Set X} {F : X → ℂ} (hF : L.Sol V F) (hV : IsPreconnected V)
    (q : L.Etale Y) (hq : proj q ∈ V) :
    ∃ F'', L.Sol V F'' ∧ q.1.2 = (F'' : Germ (𝓝 q.1.1) ℂ) := by
  obtain ⟨-, W, F', hF', hqW, -, hgerm⟩ := q.2
  obtain ⟨F'', hF'', hev⟩ := L.extend hF hV hF' hq hqW
  exact ⟨F'', hF'', hgerm.trans (Filter.Germ.coe_eq.mpr hev.symm)⟩

/-- The projection is a covering map over any open set on which solutions exist locally. -/
theorem isCoveringMapOn_proj
    (hloc : ∀ x ∈ Y, ∃ V F, L.Sol V F ∧ IsPreconnected V ∧ x ∈ V ∧ V ⊆ Y) :
    IsCoveringMapOn (proj (L := L) (Y := Y)) Y := by
  intro x hxY
  have := discreteTopology_fiber (L := L) (Y := Y) x
  refine ⟨inferInstance, ?_⟩
  obtain ⟨V, F, hF, hV, hxV, hVY⟩ := hloc x hxY
  set I := proj (L := L) (Y := Y) ⁻¹' {x}
  -- the extension of a fibre point over `V`
  have hext : ∀ i : I, ∃ F'', L.Sol V F'' ∧ i.1.1.2 = (F'' : Germ (𝓝 i.1.1.1) ℂ) := fun i ↦
    exists_extend_point hF hV i.1 (by rw [show proj i.1 = x from i.2]; exact hxV)
  choose ext hext_sol hext_germ using hext
  have hpi : ∀ i : I, i.1.1.1 = x := fun i ↦ i.2
  -- the inverse trivialization
  let G : V × I → proj (L := L) (Y := Y) ⁻¹' V := fun p ↦
    ⟨germPt (hext_sol p.2) hVY p.1.2, p.1.2⟩
  have hGcont : Continuous G := by
    refine continuous_prod_of_discrete_right.mpr fun i ↦ ?_
    exact ((continuous_germPt (hext_sol i) hVY).subtype_mk _)
  have hGinj : Function.Injective G := by
    rintro ⟨y, i⟩ ⟨y', i'⟩ h
    have h1 : (G (y, i)).1 = (G (y', i')).1 := congrArg Subtype.val h
    have hyy : y = y' := Subtype.ext (congrArg proj h1)
    subst hyy
    have hgerm : (ext i : Germ (𝓝 (y : X)) ℂ) = (ext i' : Germ (𝓝 (y : X)) ℂ) := by
      have := congrArg (fun q : L.Etale Y ↦ q.1) h1
      simp only [G, germPt] at this
      exact eq_of_heq (Sigma.mk.inj this).2
    have heq : EqOn (ext i) (ext i') V :=
      L.ident (hext_sol i) (hext_sol i') hV y.2 (Filter.Germ.coe_eq.mp hgerm)
    have hxev : ext i =ᶠ[𝓝 x] ext i' := by
      filter_upwards [(L.isOpen hF).mem_nhds hxV] with z hz
      exact heq hz
    refine Prod.ext rfl (Subtype.ext ?_)
    have hi_mem : i.1 ∈ sheet V (ext i) := ⟨by rw [show i.1.1.1 = x from hpi i]; exact hxV,
      hext_germ i⟩
    have hi'_mem : i'.1 ∈ sheet V (ext i) := by
      rw [sheet_congr (L.isOpen hF) heq]
      exact ⟨by rw [show i'.1.1.1 = x from hpi i']; exact hxV, hext_germ i'⟩
    exact injOn_proj_sheet hi_mem hi'_mem ((hpi i).trans (hpi i').symm)
  have hGsurj : Function.Surjective G := by
    rintro ⟨q, hqV⟩
    obtain ⟨F'', hF'', hgerm⟩ := exists_extend_point hF hV q hqV
    let i : I := ⟨germPt hF'' hVY hxV, rfl⟩
    refine ⟨(⟨proj q, hqV⟩, i), ?_⟩
    apply Subtype.ext
    have hev : ext i =ᶠ[𝓝 x] F'' := Filter.Germ.coe_eq.mp (hext_germ i).symm
    have heq : EqOn (ext i) F'' V := L.ident (hext_sol i) hF'' hV hxV hev
    have hqev : ext i =ᶠ[𝓝 (proj q)] F'' := by
      filter_upwards [(L.isOpen hF).mem_nhds hqV] with z hz
      exact heq hz
    have hq_mem : q ∈ sheet V (ext i) := by
      rw [sheet_congr (L.isOpen hF) heq]
      exact ⟨hqV, hgerm⟩
    exact injOn_proj_sheet (germPt_mem_sheet (hext_sol i) hVY hqV hqV) hq_mem rfl
  have hVo : IsOpen (proj (L := L) (Y := Y) ⁻¹' V) :=
    (L.isOpen hF).preimage continuous_proj
  have hGopen : IsOpenMap G := by
    intro U hU
    rw [hVo.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    have himg : Subtype.val '' (G '' U) = ⋃ i : I,
        (fun y : V ↦ germPt (hext_sol i) hVY y.2) '' {y : V | (y, i) ∈ U} := by
      ext q
      simp only [mem_image, mem_iUnion, mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨_, ⟨y, i, hyi, rfl⟩, rfl⟩
        exact ⟨i, y, hyi, rfl⟩
      · rintro ⟨i, y, hyi, rfl⟩
        exact ⟨_, ⟨y, i, hyi, rfl⟩, rfl⟩
    rw [himg]
    refine isOpen_iUnion fun i ↦ isOpen_image_germPt (hext_sol i) hVY ?_
    exact hU.preimage (continuous_id.prodMk continuous_const)
  let e := Equiv.ofBijective G ⟨hGinj, hGsurj⟩
  let H := (e.toHomeomorphOfContinuousOpen hGcont hGopen).symm
  refine ⟨V, hxV, L.isOpen hF, hVo, H, fun q ↦ ?_⟩
  have hGH : G (H q) = q := e.apply_symm_apply q
  have := congrArg (fun r ↦ proj (L := L) (Y := Y) r.1) hGH
  simpa [G] using this

omit [LocallyConnectedSpace X] in
/-- A point of the étale space in a sheet evaluates to the sheet's function. -/
theorem germEval_of_mem_sheet {V : Set X} {F : X → ℂ} {q : L.Etale Y} (hq : q ∈ sheet V F) :
    germEval q.1.2 = F (proj q) := by
  rw [hq.2]
  rfl

/-- **Monodromy theorem.** On a simply connected, locally path connected open set where
solutions exist locally, a local solution extends to a function that is locally a solution
everywhere. -/
theorem exists_global_solution (hY : IsOpen Y) [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y]
    (hloc : ∀ x ∈ Y, ∃ V F, L.Sol V F ∧ IsPreconnected V ∧ x ∈ V ∧ V ⊆ Y)
    {x₀ : X} {V₀ : Set X} {F₀ : X → ℂ} (hF₀ : L.Sol V₀ F₀) (hx₀ : x₀ ∈ V₀) (hV₀Y : V₀ ⊆ Y) :
    ∃ F : X → ℂ, F =ᶠ[𝓝 x₀] F₀ ∧ ∀ x ∈ Y, ∃ V G, L.Sol V G ∧ x ∈ V ∧ F =ᶠ[𝓝 x] G := by
  classical
  have cov := isCoveringMapOn_proj (L := L) (Y := Y) hloc
  let f : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Fl, ⟨hFl0, hFlp⟩, -⟩ := cov.existsUnique_continuousMap_lifts f
    (a₀ := ⟨x₀, hV₀Y hx₀⟩) (e₀ := germPt hF₀ hV₀Y hx₀) rfl (fun a ↦ a.2)
  have hproj : ∀ a : Y, proj (Fl a) = a.1 := fun a ↦ congrFun hFlp a
  let F : X → ℂ := fun x ↦ if hx : x ∈ Y then germEval (Fl ⟨x, hx⟩).1.2 else 0
  -- the global function agrees near each point with the sheet function there
  have key : ∀ (a : Y) {W : Set X} {G : X → ℂ}, Fl a ∈ sheet W G → F =ᶠ[𝓝 a.1] G := by
    intro a W G ha
    obtain ⟨W', G', hG', hW'c, hW'Y, haS⟩ := exists_basic_sheet_mem (Fl a)
    have hSo : IsOpen (sheet (L := L) (Y := Y) W' G') :=
      isOpen_of_mem_basicSets ⟨W', G', hG', hW'c, hW'Y, rfl⟩
    have hnhds : (Fl ⁻¹' sheet W' G') ∈ 𝓝 a := (hSo.preimage Fl.continuous).mem_nhds haS
    have hnhdsX : Subtype.val '' (Fl ⁻¹' sheet W' G') ∈ 𝓝 a.1 := by
      have := (hY.isOpenMap_subtype_val).image_mem_nhds hnhds
      simpa using this
    -- `G` and `G'` share their germ at `a`
    have hGG' : G =ᶠ[𝓝 a.1] G' := by
      have h1 : (Fl a).1.2 = (G : Germ (𝓝 (Fl a).1.1) ℂ) := ha.2
      have h2 : (Fl a).1.2 = (G' : Germ (𝓝 (Fl a).1.1) ℂ) := haS.2
      have h3 := Filter.Germ.coe_eq.mp (h1.symm.trans h2)
      rwa [show (Fl a).1.1 = a.1 from hproj a] at h3
    refine EventuallyEq.trans ?_ hGG'.symm
    filter_upwards [hnhdsX] with y hy
    obtain ⟨b, hb, rfl⟩ := hy
    simp only [F, b.2, ↓reduceDIte]
    rw [germEval_of_mem_sheet hb, show proj (Fl ⟨b.1, b.2⟩) = b.1 from hproj b]
  refine ⟨F, ?_, fun x hx ↦ ?_⟩
  · have hmem : Fl ⟨x₀, hV₀Y hx₀⟩ ∈ sheet V₀ F₀ := by
      rw [hFl0]
      exact germPt_mem_sheet hF₀ hV₀Y hx₀ hx₀
    exact key ⟨x₀, hV₀Y hx₀⟩ hmem
  · obtain ⟨V, G, hG, -, hVY, hS⟩ := exists_basic_sheet_mem (Fl ⟨x, hx⟩)
    refine ⟨V, G, hG, ?_, key ⟨x, hx⟩ hS⟩
    have := hS.1
    rwa [show (Fl ⟨x, hx⟩).1.1 = x from hproj ⟨x, hx⟩] at this

end LocalSolutions

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
