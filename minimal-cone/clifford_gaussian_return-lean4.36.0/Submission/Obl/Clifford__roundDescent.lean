import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__roundDescent.Symmetry
import Submission.Lib.CliffordRotations.RotationBounds

/-! # Descent of signed sphere fields to the weighted cone

The disk construction uses even descent and a smooth realization of the
boundary jets. The tube extension has fixed cutoff and coordinate maps.
We scale the resulting linear trace formula using the full ambient jets.
-/
open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordGauge Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordReturn Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordSobolev.Angular (smooth)
open Submission.Obl.Clifford__interiorJetBounds.Frame (compact_section)
open scoped Topology ContDiff

namespace Submission.Obl.Clifford__roundDescent

variable {H : Profile} {δ : ℝ} {J : Y → X} {k : ℕ}

theorem edge_ne {v : Fn k} (hv : Edge v) : ∃ p ∈ shell k, v p ≠ 0 := by
  by_contra! h
  obtain ⟨I,_,p,hp,he⟩ := hv.2
  have hz : smooth (0 : Fn k) := fun _ _ => contDiffAt_const
  have hz' (L : List (Spin k)) : word L (0 : Fn k) = 0 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      change rot i (word L 0) = 0
      rw [ih]
      funext x
      simp [rot, Submission.Lib.CliffordSobolev.Angular.rot]
  rw [Submission.Lib.CliffordRotations.word_congr hv.1.1 hz h I p hp,hz',Pi.zero_apply,abs_zero] at he
  exact zero_ne_one he

theorem section_bound {I : Type} {f : I → Profile} (h : UJ unitSection 3 f) :
    ∃ R > (0:ℝ), ∀ i, ∀ j ≤ 3, ∀ p ∈ unitSection, ‖iteratedFDeriv ℝ j (f i) p‖ ≤ R := by
  choose C _ hb using fun j : Fin 4 => h.bound j.val (by omega)
  obtain ⟨M,hM⟩ := (finite_range C).bddAbove
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _),fun i j hj p hp => ?_⟩
  let l : Fin 4 := ⟨j,by omega⟩
  exact (hb l i p hp).trans ((hM (mem_range_self l)).trans (le_max_right _ _))

theorem section_max {W : Profile} (hs : ∀ p ∈ unitSection, ContDiffAt ℝ ∞ W p)
    {q : Point} (hq : q ∈ unitSection) (hn : W q ≠ 0) :
    ∃ R > (0:ℝ), (∀ j ≤ 3, ∀ p ∈ unitSection, ‖iteratedFDeriv ℝ j W p‖ ≤ R) ∧
      ∃ j ≤ 3, ∃ p ∈ unitSection, ‖iteratedFDeriv ℝ j W p‖ = R := by
  let F (j : Fin 4) (p : Point) := ‖iteratedFDeriv ℝ j.val W p‖
  have hc (j : Fin 4) : ContinuousOn (F j) unitSection := fun p hp =>
    ((hs p hp).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  choose x hx hm using fun j => compact_section.exists_isMaxOn ⟨q,hq⟩ (hc j)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => F j (x j)) Finset.univ_nonempty
  have h (l : Fin 4) (p : Point) (hp : p ∈ unitSection) : F l p ≤ F j (x j) :=
    (hm l hp).trans (hj l (Finset.mem_univ _))
  refine ⟨_,?_,fun l hl => h ⟨l,by omega⟩,j.val,by omega,x j,hx j,rfl⟩
  apply lt_of_lt_of_le _ (h 0 q hq)
  change 0 < ‖iteratedFDeriv ℝ 0 W q‖
  rwa [norm_iteratedFDeriv_zero,norm_pos_iff]

theorem norm_scaled {W : Profile} {p : Point} (hs : ContDiffAt ℝ ∞ W p)
    {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (R⁻¹ • W) p‖ = R⁻¹ * ‖iteratedFDeriv ℝ j W p‖ := by
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le]

theorem scaled_ball (P : Patch H δ J) (hH : Admissible H) (T : TubeChart H δ J)
    (hk : 2 ≤ k) (D : DiskData k) (i : Ball k) {R : ℝ} (hR : 0 < R)
    (hb : ∀ j ≤ 3, ∀ p ∈ unitSection, ‖iteratedFDeriv ℝ j (P.field (D.f i)) p‖ ≤ R) :
    InBall H δ (R⁻¹ • P.field (D.f i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h₀ : Variation (0 : Profile) :=
      ⟨contDiffOn_const, fun _ _ _ _ _ => (mul_zero _).symm,
        fun _ _ _ _ _ => rfl,fun _ _ _ => (neg_zero).symm⟩
    simpa only [zero_add] using Submission.Lib.CliffordStationary.variation_add_smul
      h₀ (P.variation hH T hk D i) R⁻¹
  · intro q hq hz r hr
    obtain ⟨y,hy,rfl⟩ := T.bij.surjOn (show q ∈ {q ∈ unitSection | H q = 0} from ⟨hq,hz⟩)
    rw [Pi.smul_apply,Pi.smul_apply,P.tube_eq T _ hy hr,P.base_eq T _ hy]
    exact mul_left_comm _ _ _
  · intro p hp hn
    have h : P.field (D.f i) p ≠ 0 := fun h => hn (by simp [h])
    obtain ⟨y,hy,r,hr,a,ha,e⟩ := P.supported hp h
    exact ⟨_,(T.bij.mapsTo hy).1,(T.bij.mapsTo hy).2,r,hr,a,ha,e⟩
  · intro j hj p hp
    rw [norm_scaled ((P.field_uj D).sm i p hp) hR, inv_mul_le_iff₀ hR,mul_one]
    exact hb j hj p hp

theorem scaled_trace (P : Patch H δ J) (T : TubeChart H δ J) (D : DiskData k)
    (i : Ball k) (c : ℝ) (p : Pt k) (hp : p ∈ shell k) :
    (c • P.field (D.f i)) (base J (foot p)) = c * i.val p := by
  rw [Pi.smul_apply,P.base_eq T _ (foot_mem hp),D.trace i p hp,smul_eq_mul]

end Submission.Obl.Clifford__roundDescent

open Submission.Obl.Clifford__roundDescent

theorem Submission.Clifford.roundDescent : ∀ (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ k : ℕ, 2 ≤ k → (∃ c > (0 : ℝ), ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → ∃ W : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ W ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = c * u p) ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → ∃ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d ∧ Submission.Lib.CliffordGauge.InBall H δ W ∧ ¬ Submission.Lib.CliffordGauge.StrictBall W ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p) := by
  intro H δ J hH _ T k hk
  obtain ⟨P⟩ := patch_exists hH T
  obtain ⟨D⟩ := disk_data hk
  have h := P.field_uj D
  constructor
  · obtain ⟨R,hR,hb⟩ := section_bound h
    refine ⟨R⁻¹,inv_pos.mpr hR,fun u hu => ?_⟩
    let i : Ball k := ⟨u,hu⟩
    exact ⟨_,scaled_ball P hH T hk D i hR (hb i),scaled_trace P T D i R⁻¹⟩
  · intro v hv
    let i : Ball k := ⟨v,hv.1⟩
    obtain ⟨p,hp,hv'⟩ := edge_ne hv
    have hy := foot_mem hp
    have hn : P.field (D.f i) (base J (foot p)) ≠ 0 := by
      rw [P.base_eq T _ hy,D.trace i p hp]
      exact hv'
    obtain ⟨R,hR,hb,j,hj,q,hq,he⟩ := section_max (h.sm i) (T.bij.mapsTo hy).1 hn
    refine ⟨_,R⁻¹,inv_pos.mpr hR,scaled_ball P hH T hk D i hR hb,?_,scaled_trace P T D i R⁻¹⟩
    intro hs
    have ht := hs j hj q hq
    rw [norm_scaled (h.sm i q hq) hR, he, inv_mul_cancel₀ hR.ne'] at ht
    exact lt_irrefl _ ht
