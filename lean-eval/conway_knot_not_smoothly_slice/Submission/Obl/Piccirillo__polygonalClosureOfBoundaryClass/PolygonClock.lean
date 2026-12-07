import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.CircleClock

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Function Set
open scoped unitInterval

noncomputable section

/-- The exponential covering in turns, matching the angle used by the disk pages. -/
theorem covering_phaseCircle : IsCoveringMap phaseCircle := by
  let e := (OrderIso.mulRight₀ (2*Real.pi) Real.two_pi_pos).toHomeomorph
  convert Circle.isCoveringMap_exp.comp_homeomorph e using 1
  funext t
  change Circle.exp (2*Real.pi*t) = Circle.exp (t*(2*Real.pi))
  rw [mul_comm]

/-- Two real lifts of one circle map differ by the same integer everywhere. -/
theorem angle_lifts_differ {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f g : C(A,ℝ)) (ha : ∀ a, phaseCircle (f a) = phaseCircle (g a)) (a₀ : A) :
    ∃ k : ℤ, ∀ a, f a = g a + k := by
  obtain ⟨k,hk⟩ := phaseCircle_eq.mp (ha a₀)
  have h : phaseCircle ∘ f = phaseCircle ∘ (fun a => g a + k) := by
    funext a
    exact (ha a).trans (phaseCircle_eq.mpr ⟨k,rfl⟩).symm
  exact ⟨k,congrFun (covering_phaseCircle.eq_of_comp_eq f.continuous
    (g.continuous.add continuous_const) h a₀ hk)⟩

private theorem strictMono_of_integer_intervals {a : ℝ → ℝ}
    (h : ∀ j : ℤ, StrictMono (fun u : I => a (j+u))) : StrictMono a := by
  have hm : StrictMono (fun j : ℤ => a j) := by
    apply strictMono_int_of_lt_succ
    intro j
    simpa using h j (show (0 : I) < 1 from zero_lt_one)
  intro x y hxy
  let u (v : ℝ) : I := ⟨Int.fract v,Int.fract_nonneg v,(Int.fract_lt_one v).le⟩
  have part (v : ℝ) : (⌊v⌋ : ℝ) + (u v : ℝ) = v := by
    change (⌊v⌋ : ℝ) + (v-⌊v⌋) = v
    ring
  rcases (Int.floor_mono hxy.le).lt_or_eq with hl|hl
  · have xlt := h ⌊x⌋ (show u x < 1 from Int.fract_lt_one x)
    have yle := (h ⌊y⌋).monotone (show 0 ≤ u y from (u y).2.1)
    dsimp only at xlt yle
    rw [part] at xlt yle
    change a x < a ((⌊x⌋:ℝ)+1) at xlt
    change a ((⌊y⌋:ℝ)+0) ≤ a y at yle
    rw [add_zero] at yle
    have mid := hm.monotone (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    simp only [Int.cast_add,Int.cast_one] at mid
    exact xlt.trans_le (mid.trans yle)
  · have hsub : u x < u y := by
      change x-⌊x⌋ < y-⌊y⌋
      rw [hl]
      linarith
    have hc := h ⌊x⌋ hsub
    dsimp only at hc
    rw [part,hl,part] at hc
    exact hc

/-- Lift the angle on a polygon with a positively traversed local angle on
every edge. Over a full circuit the lift advances by a positive integral number
of turns. The resulting clock uses a full circuit as one unit of source time. -/
theorem polygon_angular_clock (g : C(ℝ,Circle)) {m : ℝ} (hm : 0 < m)
    (g₀ : g 0 = phaseCircle 0) (gp : Periodic g m)
    (edges : ∀ j : ℤ, ∃ θ : C(I,ℝ), StrictMono θ ∧
      ∀ u : I, g (j+u) = phaseCircle (θ u)) :
    ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ a 0 = 0 ∧
      (∀ t, a (t+1) = a t + k) ∧ ∀ t, phaseCircle (a t) = g (t*m) := by
  obtain ⟨f,h₀,hf⟩ := (covering_phaseCircle.existsUnique_continuousMap_lifts g 0 0 g₀.symm).exists
  have lift (t : ℝ) : phaseCircle (f t) = g t := congrFun hf t
  have inc : StrictMono f := by
    apply strictMono_of_integer_intervals
    intro j
    obtain ⟨θ,hθ,hg⟩ := edges j
    let f' : C(I,ℝ) := ⟨fun u => f (j+u), f.continuous.comp (continuous_const.add continuous_subtype_val)⟩
    obtain ⟨l,hl⟩ := angle_lifts_differ f' θ (fun u => (lift _).trans (hg u)) 0
    intro u v huv
    change f' u < f' v
    rw [hl,hl]
    exact add_lt_add_left (hθ huv) _
  let s : C(ℝ,ℝ) := ⟨fun t => f (t+m),f.continuous.comp (continuous_id.add continuous_const)⟩
  obtain ⟨k,shift⟩ := angle_lifts_differ s f (fun t => (lift _).trans ((gp t).trans (lift t).symm)) 0
  have shift' (t : ℝ) : f (t+m) = f t + k := shift t
  have hk : 0 < (k:ℝ) := by
    have h := inc (show (0:ℝ) < 0+m by simpa)
    rw [shift'] at h
    linarith
  let a (t : ℝ) := f (t*m)
  have ha : StrictMono a := fun _ _ h => inc (mul_lt_mul_of_pos_right h hm)
  have drift (t : ℝ) : a (t+1) = a t+k := by dsimp [a]; rw [add_mul,one_mul,shift']
  have sur := surjective_of_positive_drift a (f.continuous.comp (continuous_id.mul_const m)) hk drift
  have hk' : 0 < k := by exact_mod_cast hk
  refine ⟨k.toNat,ha.orderIsoOfSurjective a sur,by omega,?_,?_,fun t => lift _⟩
  · change f (0*m) = 0
    simpa using h₀
  · intro t
    change a (t+1) = a t + (k.toNat : ℝ)
    have hc : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk'.le
    rw [hc,drift]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
