import Submission.BorderedDiskUniformization.GreenBranches
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# The étale space of Green branches

Local holomorphic functions with the prescribed Green modulus form an étale
space.  Branch rigidity makes its projection a covering map.  This packages
analytic continuation in a form to which the standard simply-connected lifting
theorem applies.
-/

open LeanEval.Geometry Set Topology Filter Function
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission Rado

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Germs of local Green branches over `U`. -/
def GreenEtale (G : X → ℝ) (a : X) (U : Set X) : Type _ :=
  {p : Σ y : X, Germ (𝓝 y) ℂ // p.1 ∈ U ∧
    ∃ V F, IsOpen V ∧ p.1 ∈ V ∧ V ⊆ U ∧ IsGreenBranch G a F V ∧
      p.2 = (F : Germ (𝓝 p.1) ℂ)}

namespace GreenEtale

variable {G : X → ℝ} {a : X} {U : Set X}

/-- The sheet defined by a branch on a set. -/
def sheet (V : Set X) (F : X → ℂ) : Set (GreenEtale G a U) :=
  {q | q.1.1 ∈ V ∧ q.1.2 = (F : Germ (𝓝 q.1.1) ℂ)}

variable (G a U) in
/-- Basic opens are sheets over preconnected branch domains. -/
def basicSets : Set (Set (GreenEtale G a U)) :=
  {S | ∃ V F, IsOpen V ∧ IsPreconnected V ∧ V ⊆ U ∧
    IsGreenBranch G a F V ∧ S = sheet V F}

instance : TopologicalSpace (GreenEtale G a U) :=
  TopologicalSpace.generateFrom (basicSets G a U)

/-- Projection to the ambient surface. -/
def proj (q : GreenEtale G a U) : X := q.1.1

/-- Projection with codomain restricted to `U`. -/
def projU (q : GreenEtale G a U) : U := ⟨q.1.1, q.2.1⟩

/-- Evaluation of the represented germ. -/
noncomputable def eval (q : GreenEtale G a U) : ℂ := Rado.germValue q.1.2

theorem eval_eq_of_mem_sheet {V : Set X} {F : X → ℂ}
    {q : GreenEtale G a U} (hq : q ∈ sheet V F) :
    eval q = F (proj q) := by
  simp only [eval, proj, hq.2, Rado.germValue_coe]

theorem isTopologicalBasis_basicSets :
    TopologicalSpace.IsTopologicalBasis (basicSets G a U) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  refine ⟨?_, ?_, rfl⟩
  · rintro S₁ ⟨V₁, F₁, hV₁o, _, hV₁U, hF₁, rfl⟩
      S₂ ⟨V₂, F₂, hV₂o, _, hV₂U, hF₂, rfl⟩
      q ⟨⟨hy₁, hg₁⟩, ⟨hy₂, hg₂⟩⟩
    have hev : F₁ =ᶠ[𝓝 q.1.1] F₂ := Filter.Germ.coe_eq.mp (hg₁.symm.trans hg₂)
    have hOopen : IsOpen {x : X | F₁ =ᶠ[𝓝 x] F₂} := Rado.isOpen_eventuallyEq_nhds
    let W := connectedComponentIn
      (V₁ ∩ V₂ ∩ {x : X | F₁ =ᶠ[𝓝 x] F₂}) q.1.1
    have hWsub : W ⊆ V₁ ∩ V₂ ∩ {x : X | F₁ =ᶠ[𝓝 x] F₂} :=
      connectedComponentIn_subset _ _
    have hWo : IsOpen W := ((hV₁o.inter hV₂o).inter hOopen).connectedComponentIn
    have hqW : q.1.1 ∈ W := mem_connectedComponentIn ⟨⟨hy₁, hy₂⟩, hev⟩
    refine ⟨sheet W F₁, ⟨W, F₁, hWo, isPreconnected_connectedComponentIn,
      fun z hz ↦ hV₁U (hWsub hz).1.1, hF₁.mono fun z hz ↦ (hWsub hz).1.1, rfl⟩,
      ⟨hqW, hg₁⟩, ?_⟩
    rintro p ⟨hpW, hpF⟩
    have hp := hWsub hpW
    refine ⟨⟨hp.1.1, hpF⟩, hp.1.2, ?_⟩
    rw [hpF]
    exact Filter.Germ.coe_eq.mpr hp.2
  · rw [sUnion_eq_univ_iff]
    intro q
    obtain ⟨hqU, V, F, hVo, hqV, hVU, hF, hgerm⟩ := q.2
    let W := connectedComponentIn V q.1.1
    have hWsub : W ⊆ V := connectedComponentIn_subset _ _
    exact ⟨sheet W F, ⟨W, F, hVo.connectedComponentIn,
      isPreconnected_connectedComponentIn, hWsub.trans hVU, hF.mono hWsub, rfl⟩,
      mem_connectedComponentIn hqV, hgerm⟩

theorem isOpen_of_mem_basicSets {S : Set (GreenEtale G a U)}
    (hS : S ∈ basicSets G a U) : IsOpen S :=
  TopologicalSpace.isOpen_generateFrom_of_mem hS

theorem continuous_proj : Continuous (proj (G := G) (a := a) (U := U)) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  rw [continuous_def]
  intro O hO
  rw [(isTopologicalBasis_basicSets (G := G) (a := a) (U := U)).isOpen_iff]
  intro q hq
  obtain ⟨hqU, V, F, hVo, hqV, hVU, hF, hgerm⟩ := q.2
  have hsub : connectedComponentIn (V ∩ O) q.1.1 ⊆ V ∩ O :=
    connectedComponentIn_subset _ _
  refine ⟨sheet (connectedComponentIn (V ∩ O) q.1.1) F,
    ⟨_, F, (hVo.inter hO).connectedComponentIn, isPreconnected_connectedComponentIn,
      fun z hz ↦ hVU (hsub hz).1, hF.mono fun z hz ↦ (hsub hz).1, rfl⟩,
    ⟨mem_connectedComponentIn ⟨hqV, hq⟩, hgerm⟩, ?_⟩
  rintro p ⟨hpW, -⟩
  exact (hsub hpW).2

theorem isOpenMap_proj : IsOpenMap (proj (G := G) (a := a) (U := U)) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨q, hqO, rfl⟩
  obtain ⟨S, hSb, hqS, hSO⟩ :=
    (isTopologicalBasis_basicSets (G := G) (a := a) (U := U)).isOpen_iff.mp hO q hqO
  obtain ⟨V, F, hVo, hVc, hVU, hF, rfl⟩ := hSb
  have himg : V ⊆ proj (G := G) (a := a) (U := U) '' O := fun z hz ↦
    ⟨⟨⟨z, (F : Germ (𝓝 z) ℂ)⟩, hVU hz, V, F, hVo, hz, hVU, hF, rfl⟩,
      hSO ⟨hz, rfl⟩, rfl⟩
  exact Filter.mem_of_superset (hVo.mem_nhds hqS.1) himg

theorem injOn_proj_sheet {V : Set X} {F : X → ℂ} :
    InjOn (proj (G := G) (a := a) (U := U)) (sheet V F) := by
  rintro ⟨⟨y, γ⟩, hq⟩ hmem ⟨⟨y', γ'⟩, hq'⟩ hmem' h
  have hyy : y = y' := h
  subst hyy
  obtain ⟨-, hγ⟩ := hmem
  obtain ⟨-, hγ'⟩ := hmem'
  simp only at hγ hγ'
  subst hγ
  subst hγ'
  rfl

theorem continuous_projU : Continuous (projU (G := G) (a := a) (U := U)) :=
  Continuous.subtype_mk continuous_proj _

theorem isOpenMap_projU : IsOpenMap (projU (G := G) (a := a) (U := U)) := by
  intro O hO
  have hproj : IsOpen (proj (G := G) (a := a) (U := U) '' O) := isOpenMap_proj O hO
  have heq : projU (G := G) (a := a) (U := U) '' O =
      Subtype.val ⁻¹' (proj (G := G) (a := a) (U := U) '' O) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, hqy⟩
      refine ⟨q, hq, Subtype.ext ?_⟩
      exact hqy
  rw [heq]
  exact hproj.preimage continuous_subtype_val

/-- Local Green-branch existence and rigidity make the germ projection a
covering map over `U`. -/
theorem isCoveringMap_projU
    (hloc : ∀ y ∈ U, ∃ V F, IsOpen V ∧ IsPreconnected V ∧ y ∈ V ∧ V ⊆ U ∧
      IsGreenBranch G a F V) :
    IsCoveringMap (projU (G := G) (a := a) (U := U)) := by
  intro y
  obtain ⟨V, F, hVo, hVc, hyV, hVU, hF⟩ := hloc y.1 y.2
  let VU : Set U := Subtype.val ⁻¹' V
  let ι := {S : Set (GreenEtale G a U) //
    ∃ E : X → ℂ, IsGreenBranch G a E V ∧ S = sheet V E}
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have hι : Nonempty ι :=
    ⟨⟨sheet V F, F, hF, rfl⟩⟩
  let sheets : ι → Set (GreenEtale G a U) := fun i ↦ i.1
  have hopen_iff : ∀ i : ι, ∀ {W : Set U}, W ⊆ VU →
      (IsOpen W ↔ IsOpen (projU (G := G) (a := a) (U := U) ⁻¹' W ∩ sheets i)) := by
    intro i W hWV
    obtain ⟨E, hE, hiE⟩ := i.2
    change IsOpen W ↔ IsOpen
      (projU (G := G) (a := a) (U := U) ⁻¹' W ∩ (i.1 : Set (GreenEtale G a U)))
    rw [hiE]
    constructor
    · intro hWo
      exact (hWo.preimage continuous_projU).inter
        (isOpen_of_mem_basicSets ⟨V, E, hVo, hVc, hVU, hE, rfl⟩)
    · intro hopen
      have himage : projU (G := G) (a := a) (U := U) ''
          (projU (G := G) (a := a) (U := U) ⁻¹' W ∩ sheet V E) = W := by
        ext z
        constructor
        · rintro ⟨q, ⟨hqW, -⟩, rfl⟩
          exact hqW
        · intro hzW
          have hzV : z.1 ∈ V := hWV hzW
          let q : GreenEtale G a U :=
            ⟨⟨z.1, (E : Germ (𝓝 z.1) ℂ)⟩, z.2, V, E, hVo, hzV, hVU, hE, rfl⟩
          refine ⟨q, ⟨?_, hzV, rfl⟩, rfl⟩
          exact hzW
      rw [← himage]
      exact isOpenMap_projU _ hopen
  have hinj : ∀ i : ι, InjOn (projU (G := G) (a := a) (U := U)) (sheets i) := by
    intro i
    obtain ⟨E, hE, hiE⟩ := i.2
    change InjOn (projU (G := G) (a := a) (U := U)) i.1
    rw [hiE]
    intro q₁ hq₁ q₂ hq₂ heq
    apply injOn_proj_sheet hq₁ hq₂
    exact congrArg Subtype.val heq
  have hsurj : ∀ i : ι,
      SurjOn (projU (G := G) (a := a) (U := U)) (sheets i) VU := by
    intro i
    obtain ⟨E, hE, hiE⟩ := i.2
    change SurjOn (projU (G := G) (a := a) (U := U)) i.1 VU
    rw [hiE]
    intro z hz
    let q : GreenEtale G a U :=
      ⟨⟨z.1, (E : Germ (𝓝 z.1) ℂ)⟩, z.2, V, E, hVo, hz, hVU, hE, rfl⟩
    exact ⟨q, ⟨hz, rfl⟩, rfl⟩
  have hdisj : Pairwise (Disjoint on sheets) := by
    intro i j hij
    obtain ⟨E₁, hE₁, hiE₁⟩ := i.2
    obtain ⟨E₂, hE₂, hjE₂⟩ := j.2
    change Disjoint i.1 j.1
    rw [hiE₁, hjE₂]
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    have hev : E₁ =ᶠ[𝓝 q.1.1] E₂ :=
      Filter.Germ.coe_eq.mp (hq₁.2.symm.trans hq₂.2)
    have heqOn : EqOn E₁ E₂ V :=
      HolomorphicOn.eqOn_of_eventuallyEq hE₁.1 hE₂.1 hVo hVc hq₁.1 hev
    have hsheets : sheet (G := G) (a := a) (U := U) V E₁ = sheet V E₂ := by
      ext p
      constructor
      · rintro ⟨hpV, hp⟩
        refine ⟨hpV, hp.trans ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hVo.mem_nhds hpV] with z hz
        exact heqOn hz
      · rintro ⟨hpV, hp⟩
        refine ⟨hpV, hp.trans ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hVo.mem_nhds hpV] with z hz
        exact (heqOn hz).symm
    apply hij
    apply Subtype.ext
    exact hiE₁.trans (hsheets.trans hjE₂.symm)
  have hexhaustive : projU (G := G) (a := a) (U := U) ⁻¹' VU ⊆ ⋃ i, sheets i := by
    intro q hqV
    obtain ⟨hqU, W, E, hWo, hqW, hWU, hE, hgerm⟩ := q.2
    obtain ⟨c, hc, hevent⟩ :=
      IsGreenBranch.eventuallyEq_const_mul (G := G) (a := a)
        (F₁ := E) (F₂ := F) (V₁ := W) (V₂ := V) (y := q.1.1)
        hWo hVo hE hF hqW hqV
    let Ec : X → ℂ := fun x ↦ c * F x
    have hEc : IsGreenBranch G a Ec V := hF.const_mul hc
    let i : ι := ⟨sheet V Ec, Ec, hEc, rfl⟩
    apply mem_iUnion_of_mem i
    exact ⟨hqV, hgerm.trans (Filter.Germ.coe_eq.mpr hevent)⟩
  have htotal : Nonempty (U → GreenEtale G a U) := by
    have hexists : ∀ z : U, Nonempty (GreenEtale G a U) := by
      intro z
      obtain ⟨W, E, hWo, hWc, hzW, hWU, hE⟩ := hloc z.1 z.2
      exact ⟨⟨⟨z.1, (E : Germ (𝓝 z.1) ℂ)⟩,
        z.2, W, E, hWo, hzW, hWU, hE, rfl⟩⟩
    exact ⟨fun z ↦ Classical.choice (hexists z)⟩
  letI : Nonempty (U → GreenEtale G a U) := htotal
  let t : Bundle.Trivialization ι (projU (G := G) (a := a) (U := U)) :=
    (show IsOpen VU from hVo.preimage continuous_subtype_val).trivializationDiscrete
      sheets VU hopen_iff hinj hsurj hdisj hexhaustive
  have hyt : y ∈ t.baseSet := by
    change y.1 ∈ V
    exact hyV
  exact (IsEvenlyCovered.of_trivialization (t := t) hyt).to_isEvenlyCovered_preimage

/-- On a disk-like open set, a chosen local Green germ extends to one global
Green branch.  The global branch retains the chosen germ at the base point. -/
theorem exists_global_greenBranch
    (hUo : IsOpen U)
    (H : U ≃ₜ Metric.ball (0 : ℂ) 1)
    (hloc : ∀ y ∈ U, ∃ V F, IsOpen V ∧ IsPreconnected V ∧ y ∈ V ∧ V ⊆ U ∧
      IsGreenBranch G a F V)
    (haU : a ∈ U)
    {V₀ : Set X} {F₀ : X → ℂ}
    (hV₀o : IsOpen V₀) (haV₀ : a ∈ V₀) (hV₀U : V₀ ⊆ U)
    (hF₀ : IsGreenBranch G a F₀ V₀) :
    ∃ F : X → ℂ, IsGreenBranch G a F U ∧ F =ᶠ[𝓝 a] F₀ := by
  classical
  letI : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    Metric.contractibleSpace_ball zero_lt_one
  letI : SimplyConnectedSpace U := H.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  letI : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let q₀ : GreenEtale G a U :=
    ⟨⟨a, (F₀ : Germ (𝓝 a) ℂ)⟩,
      haU, V₀, F₀, hV₀o, haV₀, hV₀U, hF₀, rfl⟩
  let aU : U := ⟨a, haU⟩
  have hq₀ : projU q₀ = aU := rfl
  let cov : IsCoveringMap (projU (G := G) (a := a) (U := U)) :=
    isCoveringMap_projU hloc
  obtain ⟨s, hs₀, hsproj⟩ :=
    (cov.existsUnique_continuousMap_lifts (ContinuousMap.id U) aU q₀ hq₀).exists
  let fU : U → ℂ := fun x ↦ eval (s x)
  let F : X → ℂ := fun x ↦ if hx : x ∈ U then fU ⟨x, hx⟩ else 0
  have hproj : ∀ x : U, proj (s x) = x.1 := by
    intro x
    have hx := congrFun hsproj x
    exact congrArg Subtype.val hx
  have hlocal : ∀ x : U, ∃ V E, IsOpen V ∧ x.1 ∈ V ∧
      IsGreenBranch G a E V ∧ F =ᶠ[𝓝 x.1] E := by
    intro x
    obtain ⟨hsxU, W, E, hWo, hsxW, hWU, hE, hgerm⟩ := (s x).2
    let V := connectedComponentIn W (proj (s x))
    have hVsub : V ⊆ W := connectedComponentIn_subset _ _
    have hVo : IsOpen V := hWo.connectedComponentIn
    have hxV : x.1 ∈ V := by
      rw [← hproj x]
      exact mem_connectedComponentIn hsxW
    have hEV : IsGreenBranch G a E V := hE.mono hVsub
    have hsSheet : s x ∈ sheet (G := G) (a := a) (U := U) V E :=
      ⟨mem_connectedComponentIn hsxW, hgerm⟩
    have hopenSheet : IsOpen (sheet (G := G) (a := a) (U := U) V E) :=
      isOpen_of_mem_basicSets ⟨V, E, hVo, isPreconnected_connectedComponentIn,
        hVsub.trans hWU, hEV, rfl⟩
    have hpre : IsOpen (s ⁻¹' sheet (G := G) (a := a) (U := U) V E) :=
      hopenSheet.preimage s.continuous
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hpre
    have hxO : x.1 ∈ O := by
      have : x ∈ s ⁻¹' sheet (G := G) (a := a) (U := U) V E := hsSheet
      have : x ∈ Subtype.val ⁻¹' O := by rwa [hOeq]
      exact this
    refine ⟨V, E, hVo, hxV, hEV, ?_⟩
    filter_upwards [(hOo.inter hUo).mem_nhds ⟨hxO, x.2⟩] with z hz
    have hzpre : (⟨z, hz.2⟩ : U) ∈
        s ⁻¹' sheet (G := G) (a := a) (U := U) V E := by
      rw [← hOeq]
      exact hz.1
    have heval := eval_eq_of_mem_sheet hzpre
    rw [hproj ⟨z, hz.2⟩] at heval
    dsimp only [F]
    rw [dif_pos hz.2]
    exact heval
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro x hx
      obtain ⟨V, E, hVo, hxV, hE, hFE⟩ := hlocal ⟨x, hx⟩
      apply (hE.1 x hxV).congr
      have hbase : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      have hFE' : E =ᶠ[𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x))] F := by
        simpa only [hbase] using hFE.symm
      have hev := ((chartAt ℂ x).symm.continuousAt
        ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).eventually hFE'
      change ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        E ((chartAt ℂ x).symm z) = F ((chartAt ℂ x).symm z)
      exact hev
    · intro x hx
      obtain ⟨hsxU, W, E, hWo, hsxW, hWU, hE, hgerm⟩ := (s ⟨x, hx⟩).2
      have heval : eval (s ⟨x, hx⟩) = E x := by
        have := eval_eq_of_mem_sheet
          (G := G) (a := a) (U := U) ⟨hsxW, hgerm⟩
        rwa [hproj ⟨x, hx⟩] at this
      have hxW : x ∈ W := by
        change proj (s ⟨x, hx⟩) ∈ W at hsxW
        rwa [hproj ⟨x, hx⟩] at hsxW
      have hFx : F x = eval (s ⟨x, hx⟩) := by simp [F, hx, fU]
      rw [hFx, heval, hE.2 x hxW]
  · let W₀ := connectedComponentIn V₀ a
    have hW₀sub : W₀ ⊆ V₀ := connectedComponentIn_subset _ _
    have hW₀o : IsOpen W₀ := hV₀o.connectedComponentIn
    have haW₀ : a ∈ W₀ := mem_connectedComponentIn haV₀
    have hF₀W : IsGreenBranch G a F₀ W₀ := hF₀.mono hW₀sub
    have hopenSheet : IsOpen (sheet (G := G) (a := a) (U := U) W₀ F₀) :=
      isOpen_of_mem_basicSets ⟨W₀, F₀, hW₀o,
        isPreconnected_connectedComponentIn, hW₀sub.trans hV₀U, hF₀W, rfl⟩
    have hqSheet : q₀ ∈ sheet (G := G) (a := a) (U := U) W₀ F₀ :=
      ⟨haW₀, rfl⟩
    have hpreN : s ⁻¹' sheet (G := G) (a := a) (U := U) W₀ F₀ ∈ 𝓝 aU :=
      s.continuous.continuousAt (by rw [hs₀]; exact hopenSheet.mem_nhds hqSheet)
    obtain ⟨O, hOsub, hOo, haO⟩ := mem_nhds_iff.mp hpreN
    obtain ⟨T, hTo, hTeq⟩ := isOpen_induced_iff.mp hOo
    have haT : a ∈ T := by
      have : aU ∈ Subtype.val ⁻¹' T := by rwa [hTeq]
      exact this
    filter_upwards [(hTo.inter hUo).mem_nhds ⟨haT, haU⟩] with x hx
    have hxO : (⟨x, hx.2⟩ : U) ∈ O := by
      have : (⟨x, hx.2⟩ : U) ∈ Subtype.val ⁻¹' T := hx.1
      rwa [hTeq] at this
    have hsx : s ⟨x, hx.2⟩ ∈ sheet (G := G) (a := a) (U := U) W₀ F₀ :=
      hOsub hxO
    have heval := eval_eq_of_mem_sheet hsx
    rw [hproj ⟨x, hx.2⟩] at heval
    simpa [F, hx.2, fU] using heval

end GreenEtale

end

end Submission.BorderedDiskUniformization
