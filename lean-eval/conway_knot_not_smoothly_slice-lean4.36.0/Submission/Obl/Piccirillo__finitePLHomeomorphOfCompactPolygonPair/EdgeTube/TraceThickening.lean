-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceThickening.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceFactor

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- Every neighborhood of the transverse mark contains a whole copy of the
transverse space obtained by shrinking through marked embeddings. -/
def HasTransverseShrinks (m : V) : Prop :=
  ∀ N : Set V, IsOpen N → m ∈ N → ∃ d : V → V, Continuous d ∧ Injective d ∧ d m = m ∧
    (∀ x, d x ∈ N) ∧ Nonempty (TransverseIsotopy m d)

theorem normed_transverse_shrinks (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasTransverseShrinks (0:E) := by
  intro N oN zeroN
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp oN 0 zeroN
  let T (s : ℝ) (x : E) := (1+|s| *(1/ε)*‖x‖)⁻¹ • x
  have pos (s : ℝ) (x : E) : 0 < 1+|s| *(1/ε)*‖x‖ := by positivity
  have con : Continuous (uncurry T) := by
    change Continuous (fun p : ℝ × E => (1+|p.1| *(1/ε)*‖p.2‖)⁻¹ • p.2)
    fun_prop (disch := intro x; exact (pos x.1 x.2).ne')
  have inj (s : ℝ) : Injective (T s) := by
    intro x y eq
    have norms := congrArg norm eq
    simp only [T,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos _ _).le)] at norms
    rw [← div_eq_inv_mul,← div_eq_inv_mul] at norms
    have same : ‖x‖ = ‖y‖ := by
      have cross := (div_eq_div_iff (pos s x).ne' (pos s y).ne').mp norms
      linarith only [cross]
    change (1+|s| *(1/ε)*‖x‖)⁻¹ • x = (1+|s| *(1/ε)*‖y‖)⁻¹ • y at eq
    rw [same] at eq
    exact (smul_right_injective _ (inv_ne_zero (pos s y).ne')) eq
  have mark (s : ℝ) : T s 0 = 0 := by simp [T]
  refine ⟨T 1,con.comp (continuous_const.prodMk continuous_id),inj 1,mark 1,fun x => sub ?_,
    ⟨⟨T,con,fun t _ => inj t,fun x => by simp [T],fun _ => rfl,fun t _ => mark t⟩⟩⟩
  rw [mem_ball_zero_iff]
  simp only [T,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos _ _).le),← div_eq_inv_mul]
  apply (div_lt_iff₀ (pos 1 x)).mpr
  rw [abs_one,one_mul,add_comm,mul_add,← mul_assoc,div_eq_inv_mul,mul_one, mul_inv_cancel₀ hε.ne']
  linarith

/-- Restrict an ambient chart to one finite subarc, pasting the transverse
shrink above and below. Its endpoint germs provide a common tube for pasting. -/
theorem thicken_block (m : V) (shrink : HasTransverseShrinks m) (u : V × ℝ ≃ₜ V × ℝ)
    {a b : ℝ}
    (ga : ⇑u =ᶠ[𝓝 (m,a)] id) (gb : ⇑u =ᶠ[𝓝 (m,b)] id)
    (proper : ∀ t ∈ Ioo a b, (u (m,t)).2 ∈ Ioo a b) :
    ∃ f : BlockChart m a b, Nonempty (TransverseIsotopy m f.transverse) ∧
      ∀ t ∈ Icc a b, f.map (m,t) = u (m,t) := by
  classical
  let K := interior {z : V × ℝ | u z = z}
  have ka : (m,a) ∈ K := mem_interior_iff_mem_nhds.mpr ga
  have kb : (m,b) ∈ K := mem_interior_iff_mem_nhds.mpr gb
  let Y : Set (V × ℝ) := K ∪ (fun z => (u z).2) ⁻¹' Ioo a b
  have cov : {m} ×ˢ Icc a b ⊆ Y := by
    rintro ⟨x,t⟩ ⟨xm,ht⟩
    change x = m at xm
    subst x
    obtain ⟨lo,hi⟩ := (show t ∈ Icc a b from ht)
    rcases lo.eq_or_lt with h | h
    · exact Or.inl (h ▸ ka)
    rcases hi.eq_or_lt with h' | h'
    · exact Or.inl (h'.symm ▸ kb)
    · exact Or.inr (proper t ⟨h,h'⟩)
  obtain ⟨A,B,oA,_,ma,ib,good⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_interior.union (isOpen_Ioo.preimage (continuous_snd.comp u.continuous))) cov
  let N := (A ∩ (fun x : V => (x,a)) ⁻¹' K) ∩ (fun x : V => (x,b)) ⁻¹' K
  obtain ⟨d,cd,inj,dm,into,D⟩ := shrink N
    ((oA.inter (isOpen_interior.preimage (continuous_id.prodMk continuous_const))).inter
      (isOpen_interior.preimage (continuous_id.prodMk continuous_const))) ⟨⟨ma rfl,ka⟩,kb⟩
  let κ (z : V × ℝ) := (d z.1,z.2)
  have cκ : Continuous κ := (cd.comp continuous_fst).prodMk continuous_snd
  have iκ : Injective κ := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    exact Prod.ext (inj (show d x = d y from congrArg Prod.fst he))
      (show s = t from congrArg (fun z : V × ℝ => z.2) he)
  let T : Set (V × ℝ) := Prod.snd ⁻¹' Ioo a b
  let F (z : V × ℝ) := if z ∈ T then u (κ z) else κ z
  have incl (z : V × ℝ) (hz : z.2 ∈ Icc a b) : F z = u (κ z) := by
    by_cases h : z ∈ T
    · exact ite_eq_left h
    rw [show F z = κ z from ite_eq_right h]
    obtain ha | hb := (show z.2 = a ∨ z.2 = b by
      by_cases le : z.2 = a
      · exact Or.inl le
      · exact Or.inr (hz.2.eq_of_not_lt (fun h' => h ⟨lt_of_le_of_ne hz.1 (Ne.symm le),h'⟩)))
    · change (d z.1,z.2) = u (d z.1,z.2)
      rw [ha]
      exact (interior_subset (into z.1).1.2).symm
    · change (d z.1,z.2) = u (d z.1,z.2)
      rw [hb]
      exact (interior_subset (into z.1).2).symm
  have off (z : V × ℝ) (hz : z ∉ T) : F z = κ z := ite_eq_right hz
  have inside (z : V × ℝ) (hz : z ∈ T) : (F z).2 ∈ Ioo a b := by
    have h := good (show κ z ∈ A ×ˢ B from ⟨(into z.1).1.1,ib (Ioo_subset_Icc_self hz)⟩)
    rw [incl _ (Ioo_subset_Icc_self hz)]
    rcases h with fix | yes
    · rw [show u (κ z) = κ z from interior_subset fix]
      exact hz
    · exact yes
  have cF : Continuous F := by
    let P : Set (V × ℝ) := Prod.snd ⁻¹' Icc a b
    have c₁ : ContinuousOn F P := (u.continuous.comp cκ).continuousOn.congr (fun z hz => incl z hz)
    have c₂ : ContinuousOn F Tᶜ := cκ.continuousOn.congr (fun z hz => off z hz)
    have all : P ∪ Tᶜ = univ := eq_univ_of_forall (fun z => (em (z ∈ T)).imp_left (fun (hz : z ∈ T) => (show z ∈ P from Ioo_subset_Icc_self hz)))
    exact continuousOn_univ.mp (all ▸ c₁.union_of_isClosed c₂
      (isClosed_Icc.preimage continuous_snd) (isOpen_Ioo.preimage continuous_snd).isClosed_compl)
  have iF : Injective F := by
    have mem (z : V × ℝ) : F z ∈ T ↔ z ∈ T := by
      by_cases h : z ∈ T
      · exact iff_of_true (inside z h) h
      · rw [off _ h]
        rfl
    intro x y eq
    have both : x ∈ T ↔ y ∈ T := (mem x).symm.trans (eq ▸ mem y)
    by_cases h : x ∈ T
    · rw [incl _ (Ioo_subset_Icc_self h),incl _ (Ioo_subset_Icc_self (both.mp h))] at eq
      exact iκ (u.injective eq)
    · rw [off _ h,off _ (fun hy => h (both.mpr hy))] at eq
      exact iκ eq
  refine ⟨⟨F,cF,iF,d,dm,off,fun z hz => Ioo_subset_Icc_self (inside z hz)⟩,D,fun t ht => ?_⟩
  simpa [κ,dm] using incl (m,t) ht

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
