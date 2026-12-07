import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Germs

open Set Filter Topology Function

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

noncomputable section

/-- Integer translations in a spatial coordinate, preserving time. -/
def shift (i : Fin 3) (n : ℤ) (p : Q) : Q :=
  (p.1, p.2 + Pi.single i (n : ℝ))

@[simp] theorem shift_time (i : Fin 3) (n : ℤ) (p : Q) : (shift i n p).1 = p.1 := rfl

@[simp] theorem shift_same (i : Fin 3) (n : ℤ) (p : Q) :
    (shift i n p).2 i = p.2 i + n := by simp [shift]

@[simp] theorem shift_other {i j : Fin 3} (h : j ≠ i) (n : ℤ) (p : Q) :
    (shift i n p).2 j = p.2 j := by simp [shift, Pi.single_eq_of_ne h]

@[simp] theorem shift_zero (i : Fin 3) (p : Q) : shift i 0 p = p := by simp [shift]

theorem shift_add (i : Fin 3) (m n : ℤ) (p : Q) :
    shift i m (shift i n p) = shift i (m + n) p := by
  ext j
  · rfl
  · by_cases h : j = i
    · subst j
      simp
      ring
    · simp [h]

theorem shift_comm (i j : Fin 3) (m n : ℤ) (p : Q) :
    shift i m (shift j n p) = shift j n (shift i m p) := by
  simp [shift, add_right_comm]

def shiftHomeo (i : Fin 3) (n : ℤ) : Q ≃ₜ Q where
  toFun := shift i n
  invFun := shift i (-n)
  left_inv p := by simp [shift_add]
  right_inv p := by simp [shift_add]
  continuous_toFun := by unfold shift; fun_prop
  continuous_invFun := by unfold shift; fun_prop

def shifted (a : Family) (i : Fin 3) (n : ℤ) : Family :=
  let s := Family.ofHomeo (shiftHomeo i n) (shift_time i n)
  (s.symm.trans a).trans s

@[simp] theorem shifted_f (a : Family) (i : Fin 3) (n : ℤ) (p : Q) :
    (shifted a i n).f p = shift i n (a.f (shift i (-n) p)) := rfl

@[simp] theorem shifted_g (a : Family) (i : Fin 3) (n : ℤ) (p : Q) :
    (shifted a i n).g p = shift i n (a.g (shift i (-n) p)) := rfl

theorem Family.Based.at_zero {a : Family} (ha : a.Based) {p : Q} (hp : p.1 = 0) :
    a.f p = p := by simpa only [← hp] using ha p.2

theorem Family.Based.symm {a : Family} (ha : a.Based) : a.symm.Based := a.g_zero ha

theorem Family.Based.shifted {a : Family} (ha : a.Based) (i : Fin 3) (n : ℤ) :
    (shifted a i n).Based := fun x => by simp [ha.at_zero (p := shift i (-n) (0,x)) rfl, shift_add]

/-- A stretch that agrees with identity near zero and translation by one near one. -/
def stretch : ℝ ≃ₜ ℝ where
  toFun z := z + min 1 (max 0 (2*z - 1/2))
  invFun z := z - min 1 (max 0 ((2*z - 1/2) / 3))
  left_inv z := by simp only [min_def, max_def]; split_ifs <;> linarith
  right_inv z := by simp only [min_def, max_def]; split_ifs <;> linarith
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stretchIn (i : Fin 3) : Q ≃ₜ Q where
  toFun p := (p.1, fun j => if j = i then stretch (p.2 j) else p.2 j)
  invFun p := (p.1, fun j => if j = i then stretch.symm (p.2 j) else p.2 j)
  left_inv p := by ext j; · rfl
                   by_cases h : j = i <;> simp [h]
  right_inv p := by ext j; · rfl
                    by_cases h : j = i <;> simp [h]
  continuous_toFun := continuous_fst.prodMk (continuous_pi fun j => by split_ifs <;> fun_prop)
  continuous_invFun := continuous_fst.prodMk (continuous_pi fun j => by split_ifs <;> fun_prop)

theorem stretch_low (i : Fin 3) {p : Q} (h : p.2 i < 1/4) :
    ⇑(stretchIn i) =ᶠ[𝓝 p] id := by
  have he : ∀ᶠ q : Q in 𝓝 p, q.2 i < 1/4 :=
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually_lt
      (g := fun _ => (1/4 : ℝ)) continuousAt_const h
  filter_upwards [he] with q hq
  ext j
  · rfl
  · by_cases hj : j = i
    · subst j
      simp [stretchIn, stretch, min_def, max_def]
      split_ifs <;> norm_num at * <;> linarith
    · simp [stretchIn, hj]

theorem stretch_high (i : Fin 3) {p : Q} (h : p.2 i = 1) :
    ⇑(stretchIn i) =ᶠ[𝓝 p] shift i 1 := by
  have he : ∀ᶠ q : Q in 𝓝 p, 3/4 < q.2 i :=
    continuousAt_const.eventually_lt (((continuous_apply i).comp continuous_snd).continuousAt)
      (by simpa [h] using (by norm_num : (3:ℝ)/4 < 1))
  filter_upwards [he] with q hq
  ext j
  · rfl
  · by_cases hj : j = i
    · subst j
      simp [stretchIn, stretch]
      right
      linarith
    · simp [stretchIn, hj]

/-- Match a motion at one face of a slab to its translate at the other face. -/
def seam (a : Family) (i : Fin 3) : Family :=
  let h := shifted a i 1
  let k := Family.ofHomeo (stretchIn i) (fun _ => rfl)
  (((a.trans k).trans h.symm).trans k.symm).trans h

theorem seam_f (a : Family) (i : Fin 3) (p : Q) :
    (seam a i).f p = (shifted a i 1).f ((stretchIn i).symm
      ((shifted a i 1).g (stretchIn i (a.f p)))) := rfl

theorem seam_based {a : Family} (ha : a.Based) (i : Fin 3) : (seam a i).Based := by
  intro x
  have he : (shifted a i 1).g (stretchIn i (0,x)) = stretchIn i (0,x) :=
    (ha.shifted i 1).symm.at_zero (p := stretchIn i (0,x)) rfl
  rw [seam_f, ha x, he,
    (stretchIn i).symm_apply_apply, ha.shifted i 1 x]

theorem seam_low {a : Family} (ha : a.Based) (i : Fin 3) (x : E) (hx : x i < 1/4) :
    (seam a i).f =ᶠ[𝓝 (0,x)] a.f := by
  let h := shifted a i 1
  have hf : Tendsto a.f (𝓝 (0,x)) (𝓝 (0,x)) := by
    simpa only [ha x] using (a.continuousAt_f (p := (0,x)) rfl).tendsto
  have hh : h.Based := ha.shifted i 1
  have hi : Tendsto h.g (𝓝 (0,x)) (𝓝 (0,x)) := by
    change Tendsto h.symm.f _ _
    simpa only [hh.symm x] using (h.symm.continuousAt_f (p := (0,x)) rfl).tendsto
  have low := stretch_low i (p := (0,x)) hx
  filter_upwards [hf low, (hi.comp hf) low, hf (h.symm.inv_eventually (p := (0,x)) rfl)]
    with q h1 h2 h3
  change h.f ((stretchIn i).symm (h.g ((stretchIn i) (a.f q)))) = a.f q
  rw [h1, id_eq]
  change (stretchIn i) (h.g (a.f q)) = h.g (a.f q) at h2
  rw [(show (stretchIn i).symm (h.g (a.f q)) = h.g (a.f q) from
    (stretchIn i).symm_apply_eq.mpr h2.symm)]
  exact h3

theorem seam_high {a : Family} (ha : a.Based) (i : Fin 3) (x : E) (hx : x i = 1) :
    (seam a i).f =ᶠ[𝓝 (0,x)] (shifted a i 1).f := by
  have hf : Tendsto a.f (𝓝 (0,x)) (𝓝 (0,x)) := by
    simpa only [ha x] using (a.continuousAt_f (p := (0,x)) rfl).tendsto
  have high := stretch_high i (p := (0,x)) hx
  filter_upwards [hf high, high, a.inv_eventually (p := (0,x)) rfl] with q h1 h2 h3
  rw [seam_f, h1, shifted_g, shift_add, neg_add_cancel, shift_zero, h3,
    ← h2, (stretchIn i).symm_apply_apply]

end
end Submission.Obl.Piccirillo__nestedBallAnnulusChart
