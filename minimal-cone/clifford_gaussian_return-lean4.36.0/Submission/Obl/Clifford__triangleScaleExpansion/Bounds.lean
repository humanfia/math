import Submission.Lib.CliffordNewton.Symbol
import Submission.Lib.CliffordWindowChart
import Submission.Lib.CliffordElliptic.Direction

/-! Bounds for sequences on the closed triangle, and their preservation
under smooth functions of the two-jet and a bounded parameter. -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordNewton
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Lib.CliffordElliptic (UJ)
noncomputable section

namespace Submission.Obl.Clifford__triangleScaleExpansion

open Submission.Lib.CliffordAngular.Angular (dr dt jet dr_smooth dt_smooth)

abbrev Input := ℝ × Pair × Vec
abbrev Symbol := Input → ℝ

def Regular (a : Shape) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ r q : ℝ, a (r,-q) = a (r,q)

def Bounds (u : ℕ → Shape) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ domain, ‖iteratedFDeriv ℝ j (u k) z‖ ≤ C

variable {u v : ℕ → Shape} {a b : Shape}

theorem Regular.sub (ha : Regular a) (hb : Regular b) : Regular (a-b) :=
  ⟨ha.1.sub hb.1,fun r q => by simp only [Pi.sub_apply, ha.2, hb.2]⟩

theorem Regular.smul (ha : Regular a) (t : ℝ) : Regular (t • a) :=
  ⟨ha.1.const_smul t,fun r q => by simp only [Pi.smul_apply,ha.2]⟩

theorem regular_zero : Regular 0 := ⟨contDiff_const,fun _ _ => rfl⟩

theorem triangle_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  change |a*x.2 + b*y.2| ≤ a*x.1 + b*y.1 ∧ a*x.1 + b*y.1 ≤ 1
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  · simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)

theorem triangle_interior : (interior domain).Nonempty := by
  refine ⟨(1/2,0), mem_interior_iff_mem_nhds.mpr ?_⟩
  have h : IsOpen {x : Pair | |x.2| < x.1 ∧ x.1 < 1} :=
    (isOpen_lt continuous_snd.abs continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  exact mem_of_superset (h.mem_nhds (by simp; norm_num))
    (fun _ hx => ⟨hx.1.le,hx.2.le⟩)

theorem triangle_dense : domain ⊆ closure (interior domain) := by
  rw [triangle_convex.closure_interior_eq_closure_of_nonempty_interior triangle_interior]
  exact subset_closure

/-- Equality on the closed triangle determines the ambient jets there. -/
theorem jets_eq (h : EqOn a b domain) (ha : ∀ x ∈ domain, ContDiffAt ℝ ∞ a x)
    (hb : ∀ x ∈ domain, ContDiffAt ℝ ∞ b x) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j a) (iteratedFDeriv ℝ j b) domain := by
  refine EqOn.of_subset_closure ?_
    (fun x hx => ((ha x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    (fun x hx => ((hb x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    interior_subset triangle_dense
  intro x hx
  exact ((show a =ᶠ[𝓝 x] b from Filter.eventually_of_mem
    (mem_interior_iff_mem_nhds.mp hx) fun _ hy => h hy).iteratedFDeriv ℝ j).self_of_nhds

theorem Bounds.congr (h : Bounds u) (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hv : ∀ k, ∀ x ∈ domain, ContDiffAt ℝ ∞ (v k) x)
    (he : ∀ᶠ k in atTop, EqOn (v k) (u k) domain) : Bounds v := by
  intro j
  obtain ⟨C,hC⟩ := h j
  refine ⟨C, ?_⟩
  filter_upwards [hC,he] with k hk heq
  intro z hz
  rw [jets_eq heq (hv k) (fun _ _ => (hu k).contDiffAt) j hz]
  exact hk z hz

/-- Absorb finitely many early terms separately in each order. -/
theorem Bounds.uj (h : Bounds u) (hu : ∀ k, Regular (u k)) (n : ℕ) :
    UJ domain n u := by
  refine ⟨fun k _ _ => (hu k).1.contDiffAt,fun j _ => ?_⟩
  obtain ⟨C,hC⟩ := h j
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  choose M hM using fun k => compact.exists_bound_of_continuousOn
    ((hu k).1.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  obtain ⟨D,hD⟩ := ((finite_Iic N).image M).bddAbove
  refine ⟨max 0 (max C D),le_max_left _ _,fun k x hx => ?_⟩
  simp only [Pi.one_apply, mul_one]
  apply le_max_of_le_right
  rcases le_total N k with hNk|hkN
  · exact le_max_of_le_left (hN k hNk x hx)
  · exact le_max_of_le_right ((hM k x hx).trans (hD (mem_image_of_mem M hkN)))

theorem entries_smooth (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (entries a) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h
  · exact dr_smooth h
  · exact dt_smooth h
  · exact dr_smooth (dr_smooth h)
  · exact (dt_smooth (dr_smooth h)).add (dr_smooth (dt_smooth h))
  · exact dt_smooth (dt_smooth h)

abbrev Raw := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def pack (x : Raw) : Vec :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1 + x.2.2.2.2.2.1, x.2.2.2.2.2.2]

theorem pack_smooth : ContDiff ℝ ∞ pack := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [pack] <;> fun_prop

theorem uj_post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {u : ℕ → Pair → E} (h : UJ domain n u) {g : E → G} (hg : ContDiff ℝ ∞ g) :
    UJ domain n (fun k => g ∘ u k) := by
  obtain ⟨S,hS,hm⟩ := UJ.bounded h
  exact UJ.comp h (UJ.fixed ℕ n hS fun _ _ => hg.contDiffAt) hm

theorem Bounds.entries_uj (h : Bounds u) (hu : ∀ k, Regular (u k)) (n : ℕ) :
    UJ domain n (fun k => entries (u k)) := by
  have h0 := h.uj hu (n+2)
  have hr : UJ domain (n+1) (fun k => dr (u k)) := h0.dir le_rfl (1,0)
  have ht : UJ domain (n+1) (fun k => dt (u k)) := h0.dir le_rfl (0,1)
  have hrr := hr.dir (m := n) le_rfl (1,0)
  have htr := hr.dir (m := n) le_rfl (0,1)
  have hrt := ht.dir (m := n) le_rfl (1,0)
  have htt := ht.dir (m := n) le_rfl (0,1)
  exact uj_post ((h.uj hu n).pair ((hr.mono (Nat.le_succ _)).pair
    ((ht.mono (Nat.le_succ _)).pair (hrr.pair (htr.pair (hrt.pair htt)))))) pack_smooth

theorem Bounds.eval (h : Bounds u) (hu : ∀ k, Regular (u k)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) {F : Symbol} (hF : ContDiff ℝ ∞ F) :
    Bounds (fun k z => F (t k,z,entries (u k) z)) := by
  intro j
  have ht' := UJ.param domain j ht.isCompact_insert_range
    (p := t) (fun k => mem_insert_of_mem _ (mem_range_self k))
  have hi := UJ.fixed ℕ j compact (p := id) (fun _ _ => contDiffAt_id)
  have hj := uj_post (ht'.pair (hi.pair (h.entries_uj hu j))) hF
  obtain ⟨C,_,hc⟩ := UJ.bound hj j le_rfl
  exact ⟨C,Eventually.of_forall hc⟩

end Submission.Obl.Clifford__triangleScaleExpansion
