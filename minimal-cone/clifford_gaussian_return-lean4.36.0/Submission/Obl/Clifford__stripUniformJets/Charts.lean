import Submission.Obl.Clifford__stripUniformJets.Local
import Submission.Lib.CliffordStationary.Defect
import Submission.Lib.CliffordJacobi.Fold

/-! # Compact regions of regular graphs

A pair (p,t) represents a zero obtained by replacing pᵢ by −t. Keeping the
redundant coordinate lets us take a maximum on an ordinary compact set.
The cutoff depends on the squared slope and the distance to the edges
of the region. Its first two derivatives only require three jets.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordStationary (mass)
namespace Graph
open Bernstein CollarMax
variable {i : Fin 5} {p : Point} {H U V : Profile} {z : Point × ℝ} {l M δ : ℝ}

structure Good (l M : ℝ) (H : Profile) : Prop where
  sm : ∀ p, 0 < mass p → ContDiffAt ℝ ∞ H p
  hom : ∀ p, 0 < mass p → H p = 0 → fderiv ℝ H p (dilation p) = 0
  eqn : ∀ p, 0 < mass p → 0 ≤ p.2 → H p = 0 → equation l H p = 0
  low : ∀ p, mass p ∈ Icc (1/2 : ℝ) 2 → 0 ≤ p.2 → H p = 0 → Size 3 H p M

def room (i : Fin 5) (z : Point × ℝ) : ℝ :=
  1 - 4*(mass (base i z) - 1)^2 - (dot z.1.1 z.1.1 + z.1.2^2 + z.2^2)/8

def quality (i : Fin 5) (H : Profile) (z : Point × ℝ) : ℝ :=
  room i z * (gx H (base i z) i)^2

def K (i : Fin 5) (H : Profile) (δ : ℝ) : Set (Point × ℝ) :=
  {z | 0 ≤ room i z ∧ 0 ≤ z.1.2 ∧ H (base i z) = 0 ∧ δ ≤ quality i H z}

def cutF (i : Fin 5) (H : Profile) (δ : ℝ) (U : Profile) : Profile :=
  fun p => quality i H (p,U p) - δ

theorem mass_sm : ContDiff ℝ ∞ mass := by unfold mass; simp only [dot_def]; fun_prop

theorem room_sm (i : Fin 5) : ContDiff ℝ ∞ (room i) := by
  have hb := base_smooth i
  have hm := mass_sm
  unfold room
  simp only [dot_def]
  fun_prop

theorem box (h : 0 ≤ room i z) :
    mass (base i z) ∈ Icc (1/2 : ℝ) 2 ∧ room i z ≤ 1 ∧ ‖z‖ ≤ 8 := by
  have hd := CliffordJacobi.norm_sq_le z.1.1
  have he := dot_nonneg z.1.1
  unfold room at *
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · nlinarith [sq_nonneg z.1.2,sq_nonneg z.2,sq_nonneg (mass (base i z) - 1/2)]
  · nlinarith [sq_nonneg z.1.2,sq_nonneg z.2,sq_nonneg (mass (base i z) - 2)]
  · nlinarith [sq_nonneg z.1.2,sq_nonneg z.2,sq_nonneg (mass (base i z) - 1)]
  · rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_le,abs_le]
    have hx : dot z.1.1 z.1.1 + z.1.2^2 + z.2^2 ≤ 8 := by
      nlinarith [sq_nonneg (mass (base i z) - 1)]
    refine ⟨⟨?_,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (z.1.2-1),sq_nonneg (z.1.2+1),
      sq_nonneg (z.2-1),sq_nonneg (z.2+1),sq_nonneg (‖z.1.1‖-1),sq_nonneg z.1.2,sq_nonneg z.2]

theorem pos (h : 0 ≤ room i z) : 0 < mass (base i z) :=
  lt_of_lt_of_le (by norm_num) (box h).1.1

theorem quality_sm (h : ContDiffAt ℝ ∞ H (base i z)) :
    ContDiffAt ℝ ∞ (quality i H) z :=
  (room_sm i).contDiffAt.mul ((((deriv_smooth h).comp z (base_smooth i).contDiffAt).clm_apply
    (contDiffAt_const (c := space i))).pow _)

theorem compact (h : Good l M H) (i : Fin 5) (δ : ℝ) : IsCompact (K i H δ) := by
  refine (isCompact_closedBall (0 : Point × ℝ) 8).of_isClosed_subset ?_
    fun z hz => by simpa [Metric.mem_closedBall] using (box hz.1).2.2
  refine isClosed_iff_frequently.mpr fun z hz => ?_
  have hr := ge_of_tendsto_of_frequently ((room_sm i).continuous.tendsto z) (hz.mono fun _ h => h.1)
  have hd := h.sm _ (pos hr)
  exact ⟨hr,ge_of_tendsto_of_frequently (continuous_snd.comp continuous_fst |>.tendsto z)
    (hz.mono fun _ h => h.2.1),tendsto_nhds_unique_of_frequently_eq
      (hd.continuousAt.comp (base_smooth i).continuous.continuousAt) tendsto_const_nhds
      (hz.mono fun _ h => h.2.2.1),
    ge_of_tendsto_of_frequently (quality_sm hd).continuousAt (hz.mono fun _ h => h.2.2.2)⟩

theorem slope_lb (hz : z ∈ K i H δ) : √δ ≤ |gx H (base i z) i| :=
  Real.sqrt_le_iff.mpr ⟨abs_nonneg _, hz.2.2.2.trans (by
    rw [sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (box hz.1).2.1)⟩

theorem simple (h : Good l M H) (hd : 0 < δ) (hz : z ∈ K i H δ) :
    Simple (H ∘ base i) z := by
  have hp := pos hz.1
  refine ⟨?_,hz.2.2.1,?_⟩
  · filter_upwards [((mass_sm.continuous.comp (base_smooth i).continuous).tendsto z)
      (lt_mem_nhds hp)] with y hy using (h.sm _ hy).comp _ (base_smooth i).contDiffAt
  · rw [slope_diff i (h.sm _ hp),neg_ne_zero]
    exact abs_pos.mp ((Real.sqrt_pos.2 hd).trans_le (slope_lb hz))

theorem pair_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E × ℝ → ℝ} {u : E → ℝ} {a : E × ℝ} (hu : Root W a u) :
    Tendsto (fun y => (y,u y)) (𝓝 a.1) (𝓝 a) := by
  simpa only [hu.self,Prod.mk.eta,id_eq] using (continuousAt_id.prodMk_nhds hu.sm.continuousAt)

theorem cut_sm (h : Good l M H) (hz : z ∈ K i H δ)
    (hu : Root (H ∘ base i) z U) : ContDiffAt ℝ ∞ (cutF i H δ U) z.1 := by
  have hq : ContDiffAt ℝ ∞ (quality i H) (z.1,U z.1) := by
    rw [hu.self]; exact quality_sm (h.sm _ (pos hz.1))
  exact (hq.comp (f := fun y => (y,U y)) z.1 (contDiffAt_id.prodMk hu.sm)).sub contDiffAt_const

theorem near (h : Good l M H) (hd : 0 < δ) (hz : z ∈ K i H δ)
    (hu : Root (H ∘ base i) z U) :
    ∀ᶠ y in 𝓝 z.1, At i H U y ∧ 0 < mass (lift i U y) := by
  have hp := pos hz.1
  have hs := simple h hd hz
  have ht := (hs.sm.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0,1) : Point × ℝ)))
  filter_upwards [hs.near hu,(pair_tendsto hu).eventually (ht.eventually_ne hs.ne),
    (pair_tendsto hu).eventually ((mass_sm.continuous.comp (base_smooth i).continuous).continuousAt
      |>.eventually (lt_mem_nhds hp))] with y hy he hp'
  have ho := h.sm _ hp'
  exact ⟨⟨hy.sm,ho,hy.zero,by rw [slope_diff i ho,neg_ne_zero] at he; exact he⟩,hp'⟩

theorem interior (h : Good l M H) (hd : 0 < δ) (hz : z ∈ K i H δ)
    (hu : Root (H ∘ base i) z U) (hf : 0 < cutF i H δ U z.1) :
    ∀ᶠ y in 𝓝[Collar.half] z.1, (y,U y) ∈ K i H δ := by
  filter_upwards [self_mem_nhdsWithin,hu.zero.filter_mono nhdsWithin_le_nhds,
    ((cut_sm h hz hu).continuousAt.eventually (lt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds]
    with y hy he hf'
  have hq : δ < quality i H (y,U y) := sub_pos.mp hf'
  exact ⟨(pos_of_mul_pos_left (hd.trans hq) (sq_nonneg _)).le,hy,he,hq.le⟩

structure Item (i : Fin 5) (M δ : ℝ) where
  l : ℝ
  H : Profile
  p : Point
  U : Profile
  good : Good l M H
  mem : (p,U p) ∈ K i H δ
  root : Root (H ∘ base i) (p,U p) U

namespace Item

variable {a : Item i M δ}

theorem low (i : Fin 5) (M : ℝ) (hd : 0 < δ) :
    JB 3 (fun a : Item i M δ => a.p) Item.U ∧
    JB 2 (fun a : Item i M δ => a.p) (fun a => cutF i a.H δ a.U) := by
  let ι := Item i M δ
  let z := fun a : ι => (a.p,a.U a.p)
  have hz : ∀ a : ι, ‖z a‖ ≤ 8 := fun a => (box a.mem.1).2.2
  have hp : ∃ C : ℝ, ∀ a : ι, ‖a.p‖ ≤ C := ⟨8,fun a => (norm_fst_le _).trans (hz a)⟩
  have hh : JB 3 (fun a => base i (z a)) (fun a => a.H) := by
    refine JB.of_size (M := M) (fun a => a.good.sm _ (pos a.mem.1)) fun a =>
      a.good.low _ (box a.mem.1).1 ?_ a.mem.2.2.1
    rw [base_time]; exact a.mem.2.1
  have hb := (JB.ident (p := z) 3 ⟨8,hz⟩).post (base_smooth i)
  have hu : JB 3 (fun a : ι => a.p) (fun a => a.U) := by
    refine JB.implicit (H := fun a : Item i M δ => a.H ∘ base i) hp (fun a => a.root.sm)
      ⟨8,fun a => (norm_snd_le _).trans (hz a)⟩ (fun a => (simple a.good hd a.mem).sm)
      (fun a => ((simple a.good hd a.mem).near a.root).mono fun _ h => h.sm)
      (fun a => a.root.zero) (Real.sqrt_pos.2 hd) ?_ (hb.thenJ (u := fun a : Item i M δ => Item.H a) hh)
    intro a
    rw [slope_diff i (hh.sm a),abs_neg]
    exact slope_lb a.mem
  refine ⟨hu,?_⟩
  have h1 := (JB.ident 2 hp).pair (hu.mono (show 2 ≤ 3 by decide))
  have h2 := (h1.post (base_smooth i)).thenJ (u := fun a : Item i M δ => fderiv ℝ (Item.H a)) hh.diff
  have h3 := (h1.post (room_sm i)).pair h2
  exact h3.post (u := fun x : ℝ × (Point →L[ℝ] ℝ) => x.1 * x.2 (space i) ^ 2 - δ)
    (by fun_prop)
end Item

theorem start (i : Fin 5) (M : ℝ) (hd : 0 < δ) :
    ∃ B N : ℝ, ∀ (l : ℝ) (H : Profile), Good l M H → ∀ z ∈ K i H δ, ∀ U,
      Root (H ∘ base i) z U → Size 3 U z.1 B ∧ Size 2 (cutF i H δ U) z.1 N := by
  obtain ⟨h,h'⟩ := Item.low i M hd
  obtain ⟨B,hb⟩ := h.size
  obtain ⟨N,hn⟩ := h'.size
  refine ⟨B,N,fun l H hh z hz U hu => ?_⟩
  have he : (z.1,U z.1) = z := by rw [hu.self]
  let a : Item i M δ := ⟨l,H,z.1,U,hh,by rwa [he],by rwa [he]⟩
  exact ⟨hb a,hn a⟩

end Graph
end Submission.Obl.Clifford__stripUniformJets
