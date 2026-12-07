import Submission.Lib.KnotTrace
import Mathlib.Analysis.Normed.Module.ContinuousInverse

-- Adapted from: here:root
-- x0001, local smooth inverses and comparison of handle charts.
namespace Submission.Lib.TraceGluing

open Set Function Filter Topology
open scoped Topology
open Submission.Lib.KnotTrace

section Charts
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace E] [FiniteDimensional ℝ F]

/-- A smooth full-rank parametrization has local left inverses on ambient space. -/
theorem local_left_inverse {b : E → F} {x : E}
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) b x) (hi : Injective (fderiv ℝ b x)) :
    ∃ L : F → E, ContDiffAt ℝ (⊤ : ℕ∞) L (b x) ∧ ∀ᶠ p in 𝓝 x, L (b p) = p := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let g := P ∘ b
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g x := P.contDiff.contDiffAt.comp _ hs
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    (P.hasFDerivAt.comp x (hs.differentiableAt hn).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext hP)
  have hLi : ContDiffAt ℝ (⊤ : ℕ∞) (hg.localInverse hd hn) (P (b x)) := hg.to_localInverse hd hn
  exact ⟨hg.localInverse hd hn ∘ P, hLi.comp (b x) P.contDiff.contDiffAt,
    (hg.hasStrictFDerivAt hd hn).eventually_left_inverse⟩

theorem smooth_on_chart_image {U : Set E} (hU : IsOpen U) {b : E → F} {f : F → G}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) b U) (he : IsEmbedding (U.domRestrict b))
    (hi : ∀ x ∈ U, Injective (fderiv ℝ b x)) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ b) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (b '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨L, hL, hloc⟩ := local_left_inverse (hs.contDiffAt (hU.mem_nhds hx)) (hi x hx)
  have h := hf.contDiffAt (hU.mem_nhds hx)
  rw [← hloc.self_of_nhds] at h
  apply (h.comp (b x) hL).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ (mem_image_of_mem b hx)
  have hmap := he.map_nhds_eq (⟨x,hx⟩ : U)
  rw [range_domRestrict] at hmap
  change map _ _ = 𝓝[b '' U] b x at hmap
  change f =ᶠ[𝓝[b '' U] b x] (f ∘ b) ∘ L
  rw [← hmap]
  exact ((continuous_subtype_val.continuousAt (x := (⟨x,hx⟩ : U))).eventually hloc).mono
    fun y hy => by change f (b y.val) = f (b (L (b y.val))); rw [hy]

end Charts

private theorem chart_nhdsWithin {X : Type*} [TopologicalSpace X] {s U : Set X} {x : X}
    (hs : x ∈ s) (hx : x ∈ U) (h : IsOpen (Subtype.val ⁻¹' U : Set s)) : U ∈ 𝓝[s] x := by
  rw [← map_nhds_subtype_val (⟨x,hs⟩ : s)]
  exact h.mem_nhds (x := (⟨x,hs⟩ : s)) hx

private noncomputable def compareCharts {A B X Y : Type*} [Nonempty A] [Nonempty B]
    (U : Set A) (V : Set B) (b : A → X) (h : B → X) (b' : A → Y) (h' : B → Y) (x : X) : Y := by
  classical
  exact if x ∈ b '' U then b' (invFunOn b U x) else h' (invFunOn h V x)

private theorem compareCharts_eq {A B X Y : Type*} [Nonempty A] [Nonempty B]
    {U : Set A} {V : Set B} {b : A → X} {h : B → X} (b' : A → Y) (h' : B → Y)
    (hb : InjOn b U) (hh : InjOn h V)
    (compat : ∀ x ∈ U, ∀ p ∈ V, b x = h p → b' x = h' p) :
    EqOn (compareCharts U V b h b' h' ∘ b) b' U ∧ EqOn (compareCharts U V b h b' h' ∘ h) h' V := by
  classical
  constructor
  · intro x hx
    simp [compareCharts, mem_image_of_mem b hx, hb.leftInvOn_invFunOn hx]
  · intro p hp
    by_cases hmem : h p ∈ b '' U
    · obtain ⟨a, ha, he⟩ := hmem
      rw [Function.comp_apply, ← he, compareCharts, ite_eq_left (mem_image_of_mem b ha),
        hb.leftInvOn_invFunOn ha]
      exact compat a ha p hp he
    · simp [compareCharts, hmem, hh.leftInvOn_invFunOn hp]

private theorem open_embedding_of_full_rank {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {U : Set E} (hU : IsOpen U) {b : E → F}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) b U) (hinj : InjOn b U) (hi : ∀ p ∈ U, Injective (fderiv ℝ b p)) :
    IsOpenEmbedding (U.domRestrict b) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hs.continuousOn)
    (fun x y h => Subtype.ext (hinj x.2 y.2 h))
  apply IsOpenMap.of_nhds_le
  rintro ⟨x,hx⟩
  let A := fderiv ℝ b x
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr (hi x hx))
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hdim).mp (hi x hx)))
  have hd : HasFDerivAt b (e : E →L[ℝ] F) x :=
    ((hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
  have hm := ((hs.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt hd (by decide)).map_nhds_eq_of_equiv
  change 𝓝 (b x) ≤ map (b ∘ Subtype.val) (𝓝 (⟨x,hx⟩ : U))
  rw [← map_map, hU.isOpenEmbedding_subtypeVal.map_nhds_eq]
  exact hm.ge

private theorem smooth_on_chart_cover {A B X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set A} {V : Set B} (hu : IsOpen U) (hv : IsOpen V) {b : A → X} {h : B → X}
    (bsm : ContDiffOn ℝ (⊤ : ℕ∞) b U) (bem : IsEmbedding (U.domRestrict b))
    (bim : ∀ p ∈ U, Injective (fderiv ℝ b p))
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) h V) (hem : IsEmbedding (V.domRestrict h))
    (him : ∀ p ∈ V, Injective (fderiv ℝ h p))
    {T : Set X} (hT : T = b '' U ∪ h '' V)
    (bop : IsOpen (Subtype.val ⁻¹' (b '' U) : Set T)) (hop : IsOpen (Subtype.val ⁻¹' (h '' V) : Set T))
    {f : X → Y} (fb : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ b) U)
    (fh : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ h) V) : ContDiffOn ℝ (⊤ : ℕ∞) f T := by
  intro x hx
  rcases (show x ∈ b '' U ∪ h '' V from hT ▸ hx) with hxb | hxh
  · exact (smooth_on_chart_image hu bsm bem bim fb x hxb).mono_of_mem_nhdsWithin
      (chart_nhdsWithin hx hxb bop)
  · exact (smooth_on_chart_image hv hsm hem him fh x hxh).mono_of_mem_nhdsWithin
      (chart_nhdsWithin hx hxh hop)

/-- Realizing the prescribed attachment by an embedded open two-handle in four-space
suffices for an embedding of the abstractly presented trace. -/
theorem embedsInFour_of_handle_extension {J : LeanEval.KnotTheory.Knot} {T : Set TraceSpace}
    (tr : IsZeroTrace J T) (extend : ∀ tube, IsZeroFraming J tube →
      ∃ H : Plane × Plane → FourSpace, ContDiffOn ℝ (⊤ : ℕ∞) H twoHandle ∧ InjOn H twoHandle ∧
        (∀ p ∈ twoHandle, Injective (fderiv ℝ H p)) ∧
        ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle, a = H p ↔ p ∈ overlap ∧ a = attach tube p) :
    EmbedsInFour T := by
  obtain ⟨tube, b, h, zf, ⟨bs,be,bi⟩, ⟨hs,he,hi⟩, hT, bo, ho, compat⟩ := tr
  obtain ⟨H, Hs, Hj, Hi, Hc⟩ := extend tube zf
  have uz : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const
  have hrad : Continuous radius := by delta radius; fun_prop
  have ut : IsOpen twoHandle := (isOpen_lt (hrad.comp continuous_fst) continuous_const).inter
    (isOpen_lt (hrad.comp continuous_snd) continuous_const)
  have bj : InjOn b zeroHandle := fun x hx y hy hxy =>
    congrArg Subtype.val (@be.injective ⟨x,hx⟩ ⟨y,hy⟩ hxy)
  have hj : InjOn h twoHandle := fun x hx y hy hxy =>
    congrArg Subtype.val (@he.injective ⟨x,hx⟩ ⟨y,hy⟩ hxy)
  let f := compareCharts zeroHandle twoHandle b h id H
  let g := compareCharts zeroHandle twoHandle id H b h
  obtain ⟨fb,fh⟩ : EqOn (f ∘ b) id zeroHandle ∧ EqOn (f ∘ h) H twoHandle :=
    compareCharts_eq id H bj hj (fun a ha p hp eq => (Hc a ha p hp).mpr ((compat a ha p hp).mp eq))
  obtain ⟨gb,gh⟩ : EqOn (g ∘ id) b zeroHandle ∧ EqOn (g ∘ H) h twoHandle :=
    compareCharts_eq b h (injOn_id _) Hj (fun a ha p hp eq => (compat a ha p hp).mpr ((Hc a ha p hp).mp eq))
  have Hemb := open_embedding_of_full_rank
    (by norm_num [Module.finrank_prod, Plane, FourSpace, LeanEval.KnotTheory.R3, finrank_euclideanSpace_fin])
    ut Hs Hj Hi
  have htarget : f '' T = id '' zeroHandle ∪ H '' twoHandle := by
    rw [hT, image_union, ← image_comp, ← image_comp, fb.image_eq, fh.image_eq]
  have Hopen := Hemb.isOpen_range
  rw [range_domRestrict] at Hopen
  have iopen : IsOpen (id '' zeroHandle) := by simpa using uz
  refine ⟨f, g, smooth_on_chart_cover uz ut bs be bi hs he hi hT bo ho
    (contDiff_id.contDiffOn.congr fb) (Hs.congr fh), ?_, ?_⟩
  · apply smooth_on_chart_cover uz ut contDiff_id.contDiffOn uz.isOpenEmbedding_subtypeVal.isEmbedding
      (fun p _ => by rw [fderiv_id]; exact injective_id) Hs Hemb.isEmbedding Hi htarget
      (iopen.preimage continuous_subtype_val) (Hopen.preimage continuous_subtype_val)
      (bs.congr gb) (hs.congr gh)
  · rintro x hx
    rcases (show x ∈ b '' zeroHandle ∪ h '' twoHandle from hT ▸ hx) with ⟨a,ha,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (congrArg g (fb ha)).trans (gb ha)
    · exact (congrArg g (fh hp)).trans (gh hp)

end Submission.Lib.TraceGluing
