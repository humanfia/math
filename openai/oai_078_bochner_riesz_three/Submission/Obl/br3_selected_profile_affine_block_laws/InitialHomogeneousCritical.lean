/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/InitialHomogeneousCritical.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/InitialHomogeneousCritical.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/InitialHomogeneousCritical.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CapPartSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousSaturationDiagonal
import Submission.Lib.BR3DepthProfiles.CriticalSequence

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3Homogenization.CountablePartitions
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

/-- Homogenize an ACTUAL critical input before constructing its meshes
or path/time limits. The selected cap tests retain their exact original
particle/column indices and physical coordinates. Every future subpower
dominated law inherits all countably many homogeneous profiles. -/
theorem exists_initial_homogeneous_critical_parts {γ β m : ℝ}
    (S : CriticalSequence γ β m) (Hbase : FiniteBound γ β m)
    {Parent Child : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
    (cap : ℕ → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    (X : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Parent l j)
    (Y : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Child l j)
    (P : Partition cap S.ρ (fun l => Function.uncurry (S.data l).p) X Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ z : (l : ℕ) → Tag cap (P.stage (φ l)),
      ∃ hz : ∀ l, z l ∈ P.kept (φ l),
      ∃ hmass : ∀ l, 0 < (P.parts (φ l) (z l)).mass,
        Tendsto (fun l => (capPartData (S.data (φ l))
          (fun j : Fin (P.stage (φ l)) => X (φ l) j)
          (fun j : Fin (P.stage (φ l)) => Y (φ l) j)
          (fun j : Fin (P.stage (φ l)) => cap j + 1)
          (P.parts (φ l)) (P.kept (φ l)) (P.disjoint (φ l))
          (S.precision_pos (φ l)) (S.precision_lt_one (φ l)) (z l) (hz l) (hmass l)).excess)
          atTop (𝓝 β) ∧
        ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (cap j + 1)) ∧
          (∀ j, Tendsto (fun l => indexedPartCenter P φ z l j) atTop (𝓝 (d j))) ∧
          ∀ (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (φ l)).n × Fin (S.data (φ l)).m → ℝ),
            (∀ l, 0 < K l) → (∀ l ω, 0 ≤ q l ω) → (∀ l, ∑ ω, q l ω = 1) →
            Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (φ l))) atTop (𝓝 0) →
            (∀ l ω, q l ω ≤ K l * (P.parts (φ l) (z l)).law ω) →
            ∀ j, Homogeneous (fun l => S.ρ (φ l)) q (fun l => X (φ l) j) (fun l => Y (φ l) j) (d j) := by
  let p (l : ℕ) := Function.uncurry (S.data l).p
  have hp (l : ℕ) (ω : Fin (S.data l).n × Fin (S.data l).m) : 0 ≤ p l ω :=
    (S.data l).nonneg ω.1 ω.2
  have hp1 (l : ℕ) : ∑ ω, p l ω = 1 := by
    simpa only [p, Fintype.sum_prod_type, Function.uncurry_apply_pair] using (S.data l).prob
  let C (l : ℕ) := Real.log (Fintype.card (Option (Tag cap (P.stage l)))) / Real.log (1 / S.ρ l)
  let η (l : ℕ) := |(S.data l).excess - β|
  have hC : Tendsto C atTop (𝓝 0) :=
    homogeneousPartTag_log_card_tendsto P S.precision_pos S.precision_lt_one S.precision_tendsto
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (S.excess_tendsto.sub (tendsto_const_nhds (x := β))).abs
  have he (l : ℕ) : 0 < Real.log (1 / S.ρ l) :=
    Real.log_pos ((one_lt_div (S.precision_pos l)).mpr (S.precision_lt_one l))
  let Q (_ : ℕ) (κ : ℝ) (l : ℕ) := ∀ B : FiniteCapData γ (S.ρ l) (S.a l), B.excess ≤ β + κ
  have hQ (k : ℕ) (κ : ℝ) (hκ : 0 < κ) : ∀ᶠ l in atTop, Q k κ l := by
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := Hbase κ hκ
    filter_upwards [S.precision_tendsto.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))] with l hl
    exact Hρ (S.ρ l) (S.precision_pos l) hl (S.a l) (S.aspect_pos l).le (S.aspect_le l)
  obtain ⟨φ, hφ, Hφ, hMpos, hbudget⟩ := exists_homogeneous_saturation_precision (I := fun _ => Fin 1)
    P S.precision_pos S.precision_lt_one S.precision_tendsto hp hp1
    (fun _ l _ => η l + 2 * C l)
    (fun _ l _ => add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (he l).le)))
    (fun _ _ => by simpa only [add_zero, mul_zero] using hη.add (hC.const_mul 2)) Q hQ
  let κ := homogeneousMenuSlack (fun _ => Fin 1)
  let R (l : ℕ) := η (φ l) +
    5 * Real.log (Fintype.card (Option (Tag cap (P.stage (φ l))))) / Real.log (1 / S.ρ (φ l)) + κ l
  let M (l : ℕ) := ∑ z ∈ P.kept (φ l), (P.parts (φ l) z).mass
  let ε (l : ℕ) := 4 * R l / M l
  have hR : Tendsto R atTop (𝓝 0) := by
    apply hbudget.congr'
    apply Eventually.of_forall
    intro l
    simp only [Fin.sum_univ_one]
    dsimp only [R, C]
    ring
  have hM := (P.retained_mass_tendsto hp hp1).comp hφ.tendsto_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (hR.const_mul 4).div hM one_ne_zero
    simp only [mul_zero, zero_div] at h
    exact h.congr' (Eventually.of_forall fun l => rfl)
  have hchoose (l : ℕ) := exists_near_critical_cap_part (S.data (φ l))
    (fun j : Fin (P.stage (φ l)) => X (φ l) j) (fun j : Fin (P.stage (φ l)) => Y (φ l) j)
    (fun j : Fin (P.stage (φ l)) => cap j + 1) (P.parts (φ l)) (P.kept (φ l)) (P.disjoint (φ l)) (hMpos l)
    (S.precision_pos (φ l)) (S.precision_lt_one (φ l)) (homogeneousMenuSlack_pos (fun _ => Fin 1) l).le
    (β := β) (η := η (φ l)) (by have h := neg_abs_le ((S.data (φ l)).excess - β); dsimp only [η]; linarith only [h])
    (Hφ l)
  choose z hz hzpos hzm hzscore using hchoose
  let D (l : ℕ) := capPartData (S.data (φ l))
    (fun j : Fin (P.stage (φ l)) => X (φ l) j) (fun j : Fin (P.stage (φ l)) => Y (φ l) j)
    (fun j : Fin (P.stage (φ l)) => cap j + 1) (P.parts (φ l)) (P.kept (φ l)) (P.disjoint (φ l))
    (S.precision_pos (φ l)) (S.precision_lt_one (φ l)) (z l) (hz l) (hzpos l)
  have hDlo (l : ℕ) : β - ε l ≤ (D l).excess := by
    have h := hzscore l
    change β + κ l - ε l ≤ (D l).excess at h
    linarith only [h, (homogeneousMenuSlack_pos (fun _ => Fin 1) l).le]
  have hDup (l : ℕ) : (D l).excess ≤ β + κ l := Hφ l (D l)
  have hDlim : Tendsto (fun l => (D l).excess) atTop (𝓝 β) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hε)
      (by simpa only [add_zero] using tendsto_const_nhds.add (homogeneousMenuSlack_tendsto (fun _ => Fin 1))) hDlo hDup
  let P' := reindexHomogeneousPartition P φ hφ
  obtain ⟨d, hd, ψ, hψ, hcenter⟩ := P'.select_profiles hcap z
  refine ⟨φ ∘ ψ, hφ.comp hψ, (fun l => z (ψ l)), (fun l => hz (ψ l)), (fun l => hzpos (ψ l)), ?_, d, hd, ?_, ?_⟩
  · exact hDlim.comp hψ.tendsto_atTop
  · intro j
    exact hcenter j
  · intro K q hK hq hq1 hcost hdom
    exact P'.inherited_profiles (fun l => hp (φ l)) (fun l => hp1 (φ l))
      (fun l => S.precision_pos (φ l)) (fun l => S.precision_lt_one (φ l))
      ((log_precision_tendsto S.precision_pos S.precision_tendsto).comp hφ.tendsto_atTop)
      z hz hψ hcenter K q hK hq hq1 hcost hdom

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
