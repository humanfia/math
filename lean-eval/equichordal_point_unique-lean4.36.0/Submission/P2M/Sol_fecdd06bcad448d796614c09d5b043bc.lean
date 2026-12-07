import Submission.P2M.Context_0adbad277d2540eca0e912a38343b14b
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_scaling_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_exists_unique_integer_rescaling_in_band
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
                                                                         
                                                                                
                                                      
                                              
                                     
                     

open Geometry.Equichordal Set

private theorem compact_bands {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x)
    (hact : ∀ n : ℤ, Continuous (fun x : X => n +ᵥ x))
    (hband : IsCompact {x | a ≤ r x ∧ r x ≤ a / μ})
    (l u : ℝ) (hl : 0 < l) (hu : 0 < u) :
    IsCompact {x | l ≤ r x ∧ r x ≤ u} := by
  have hsc := cyclic_action_scaling_coordinate r μ (ne_of_gt hμ0) hscale
  have hμinv : 1 < μ⁻¹ := (one_lt_inv₀ hμ0).2 hμ1
  obtain ⟨lo, hlo⟩ := exists_mem_Ico_zpow (div_pos ha hu) hμinv
  obtain ⟨hi, hhi⟩ := exists_mem_Ico_zpow (div_pos (div_pos ha hμ0) hl) hμinv
  let J : Set ℤ := Icc (-hi) (-lo)
  have hJ : J.Finite := finite_Icc _ _
  have hcomp : IsCompact (⋃ n ∈ J,
      (fun x : X => (-n) +ᵥ x) '' {x | a ≤ r x ∧ r x ≤ a / μ}) :=
    hJ.isCompact_biUnion fun n _ => hband.image (hact (-n))
  apply hcomp.of_isClosed_subset
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
  intro x hx
  obtain ⟨n, hn, _⟩ := exists_unique_integer_rescaling_in_band
    μ (r x) a hμ0 hμ1 (hrpos x) ha
  have hp : 0 < μ ^ n := zpow_pos hμ0 n
  have hlow : a / u ≤ μ ^ n := by
    apply (div_le_iff₀ hu).mpr
    exact hn.1.trans (mul_le_mul_of_nonneg_left hx.2 hp.le)
  have hhigh : μ ^ n ≤ (a / μ) / l := by
    apply (le_div_iff₀ hl).mpr
    exact (mul_le_mul_of_nonneg_left hx.1 hp.le).trans hn.2.le
  have hnlo : n ≤ -lo := by
    apply (zpow_le_zpow_iff_right_of_lt_one₀ hμ0 hμ1).mp
    simpa only [inv_zpow, zpow_neg] using hlo.1.trans hlow
  have hnhi : -(hi + 1) < n := by
    apply (zpow_lt_zpow_iff_right_of_lt_one₀ hμ0 hμ1).mp
    simpa only [inv_zpow, zpow_neg] using hhigh.trans_lt hhi.2
  refine mem_iUnion₂.mpr ⟨n, ⟨by omega, hnlo⟩, n +ᵥ x, ?_, ?_⟩
  · simpa only [mem_ofPred_eq, hsc] using And.intro hn.1 hn.2.le
  · simp

theorem _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x)
    (hact : ∀ n : ℤ, Continuous (fun x : X => n +ᵥ x))
    (hband : IsCompact {x | a ≤ r x ∧ r x ≤ a / μ}) :
    IsProperMap (fun x => (⟨r x, hrpos x⟩ : {t : ℝ // 0 < t})) := by
  let f : X → {t : ℝ // 0 < t} := fun x => ⟨r x, hrpos x⟩
  have hf : Continuous f := hr.subtype_mk _
  let : LocallyCompactSpace {t : ℝ // 0 < t} := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, ?_⟩
  intro K hK
  by_cases hne : K.Nonempty
  · obtain ⟨l, hlK, hmin⟩ := hK.exists_isMinOn hne continuous_subtype_val.continuousOn
    obtain ⟨u, huK, hmax⟩ := hK.exists_isMaxOn hne continuous_subtype_val.continuousOn
    apply (compact_bands r hr hrpos μ a hμ0 hμ1 ha hscale hact hband
      l u l.property u.property).of_isClosed_subset (hK.isClosed.preimage hf)
    intro x hx
    exact ⟨hmin hx, hmax hx⟩
  · simp only [not_nonempty_iff_eq_empty.mp hne, preimage_empty]
    exact isCompact_empty

