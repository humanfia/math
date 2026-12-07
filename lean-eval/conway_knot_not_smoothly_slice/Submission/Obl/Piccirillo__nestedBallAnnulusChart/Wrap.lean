import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Seam

open Set Topology Filter Function

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

noncomputable section

def copy (f : Q → Q) (i : Fin 3) (n : ℤ) (p : Q) : Q :=
  shift i n (f (shift i (-n) p))

theorem copy_add (f : Q → Q) (i : Fin 3) (m n : ℤ) :
    copy (copy f i n) i m = copy f i (m+n) := by
  funext p
  simp [copy, shift_add, add_comm]

theorem copy_zero (f : Q → Q) (i : Fin 3) : copy f i 0 = f := by funext p; simp [copy]

theorem copy_congr {f g : Q → Q} {i : Fin 3} {n : ℤ} {p : Q}
    (h : f =ᶠ[𝓝 (shift i (-n) p)] g) : copy f i n =ᶠ[𝓝 p] copy g i n :=
  (h.comp_tendsto (shiftHomeo i (-n)).continuous.continuousAt.tendsto).fun_comp (shift i n)

def Matches (f : Q → Q) (i : Fin 3) : Prop :=
  ∀ x : E, x i = 0 → copy f i (-1) =ᶠ[𝓝 (0,x)] f

theorem matches_seam {a : Family} (ha : a.Based) (i : Fin 3) :
    Matches (seam a i).f i := by
  intro x hx
  let y := (shift i 1 (0,x)).2
  have hy : y i = 1 := by simp [y, hx]
  have heq : copy (seam a i).f i (-1) =ᶠ[𝓝 (0,x)] copy (copy a.f i 1) i (-1) := by
    apply copy_congr
    rw [neg_neg]
    exact seam_high ha i y hy
  simpa only [copy_add, neg_add_cancel, copy_zero] using heq.trans (by
    rw [copy_add, neg_add_cancel, copy_zero]
    exact (seam_low ha i x (by rw [hx]; norm_num)).symm : copy (copy a.f i 1) i (-1) =ᶠ[𝓝 (0,x)] (seam a i).f)

theorem matches_seam_inv {a : Family} (ha : a.Based) (i : Fin 3) :
    Matches (seam a i).g i := by
  intro x hx
  let s := seam a i
  let b := shifted s i (-1)
  have h : b.f =ᶠ[𝓝 (0,x)] s.f := matches_seam ha i x hx
  have hh := Family.inverse_germ_eq (a := b) (b := s) rfl h
  rwa [((seam_based ha i).shifted i (-1)) x] at hh

def tile (f : Q → Q) (i : Fin 3) (p : Q) : Q :=
  copy f i ⌊p.2 i⌋ p

/-- Commutation with the deck translations in a specified coordinate. -/
def Along (f : Q → Q) (i : Fin 3) : Prop :=
  ∀ (n : ℤ) (p : Q), f (shift i n p) = shift i n (f p)

theorem tile_along (f : Q → Q) (i : Fin 3) : Along (tile f i) i := by
  intro n p
  simp only [tile, shift_same, Int.floor_add_intCast, copy, shift_add]
  congr 1 <;> abel_nf

theorem tile_center {f : Q → Q} {i : Fin 3} (hf : Matches f i) (x : E)
    (hx : x i ∈ Ico (0:ℝ) 1) : tile f i =ᶠ[𝓝 (0,x)] f := by
  have hc : Continuous (fun p : Q => p.2 i) := (continuous_apply i).comp continuous_snd
  have hi : ∀ᶠ p : Q in 𝓝 (0,x), p.2 i < 1 := hc.continuousAt.eventually_lt continuousAt_const hx.2
  have H (q : Q) (h₀ : 0 ≤ q.2 i) (h₁ : q.2 i < 1) : tile f i q = f q := by
    rw [tile, Int.floor_eq_zero_iff.mpr ⟨h₀,h₁⟩, copy_zero]
  rcases hx.1.eq_or_lt with hx | hx
  · have hl : ∀ᶠ p : Q in 𝓝 (0,x), -1 < p.2 i :=
      continuousAt_const.eventually_lt hc.continuousAt (by dsimp; linarith)
    filter_upwards [hi, hl, hf x hx.symm] with q h₁ h₂ he
    rcases le_or_gt 0 (q.2 i) with h | h
    · exact H q h h₁
    · have hn : ⌊q.2 i⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      simpa only [tile, hn] using he
  · filter_upwards [hi, continuousAt_const.eventually_lt hc.continuousAt hx] with q h₁ h₂
    exact H q h₂.le h₁

theorem tile_local {f : Q → Q} {i : Fin 3} (hf : Matches f i) (x : E) :
    tile f i =ᶠ[𝓝 (0,x)] copy f i ⌊x i⌋ := by
  let n := ⌊x i⌋
  let y := (shift i (-n) (0,x)).2
  have hy : y i ∈ Ico (0:ℝ) 1 := by
    simp only [y, shift_same, Int.cast_neg, n, mem_Ico]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  have hh : copy (tile f i) i n =ᶠ[𝓝 (0,x)] copy f i n :=
    copy_congr (tile_center hf y hy)
  have he : copy (tile f i) i n = tile f i := by
    funext p
    rw [copy, tile_along f i (-n) p, shift_add, add_neg_cancel, shift_zero]
  simpa only [he] using hh

private theorem tile_chart (a : Family) (i : Fin 3) (ha : a.Based)
    (hf : Matches a.f i) (hg : Matches a.g i) (x : E) :
    ∃ e : Q ≃ₜ Q, tile a.f i =ᶠ[𝓝 (0, x)] ⇑e ∧
      tile a.g i =ᶠ[𝓝 (tile a.f i (0, x))] ⇑e.symm := by
  let b := shifted a i ⌊x i⌋
  have h : tile a.f i =ᶠ[𝓝 (0,x)] b.f := tile_local hf x
  have j : tile a.g i =ᶠ[𝓝 (0,x)] b.g := tile_local hg x
  obtain ⟨e,ef,eg⟩ := b.chart x
  have hb : b.f (0,x) = (0,x) := ha.shifted i _ x
  rw [hb] at eg
  rw [h.eq_of_nhds, hb]
  exact ⟨e,h.trans ef,j.trans eg⟩

/-- Wrap the slab into a periodically repeated family. -/
def wrap (a : Family) (ha : a.Based) (i : Fin 3) : Family where
  f := tile (seam a i).f i
  g := tile (seam a i).g i
  time_f _ := (seam a i).time_f _
  time_g _ := (seam a i).time_g _
  chart := tile_chart _ i (seam_based ha i) (matches_seam ha i) (matches_seam_inv ha i)
  invChart := tile_chart (seam a i).symm i (seam_based ha i).symm
    (matches_seam_inv ha i) (matches_seam ha i)

theorem wrap_based {a : Family} (ha : a.Based) (i : Fin 3) : (wrap a ha i).Based :=
  fun x => (seam_based ha i).shifted i ⌊x i⌋ x

theorem wrap_agrees {a : Family} (ha : a.Based) (i : Fin 3) (x : E)
    (hx : x i ∈ Ico (0:ℝ) (1/4)) : (wrap a ha i).f =ᶠ[𝓝 (0,x)] a.f :=
  (tile_center (matches_seam ha i) x ⟨hx.1, lt_trans hx.2 (by norm_num)⟩).trans
    (seam_low ha i x hx.2)

def Family.PeriodicIn (a : Family) (i : Fin 3) : Prop := Along a.f i ∧ Along a.g i

theorem wrap_periodic {a : Family} (ha : a.Based) (i : Fin 3) :
    (wrap a ha i).PeriodicIn i := ⟨tile_along _ _, tile_along _ _⟩

theorem Along.comp {f g : Q → Q} {j : Fin 3} (hf : Along f j) (hg : Along g j) :
    Along (f ∘ g) j := fun n p => by simp only [comp_apply, hg n p, hf n (g p)]

theorem Family.PeriodicIn.trans {a b : Family} {j : Fin 3} (ha : a.PeriodicIn j)
    (hb : b.PeriodicIn j) : (a.trans b).PeriodicIn j := ⟨hb.1.comp ha.1, ha.2.comp hb.2⟩

theorem Family.PeriodicIn.symm {a : Family} {j : Fin 3} (ha : a.PeriodicIn j) :
    a.symm.PeriodicIn j := ⟨ha.2,ha.1⟩

theorem Along.copy {f : Q → Q} {j : Fin 3} (hf : Along f j) (i : Fin 3) (m : ℤ) :
    Along (copy f i m) j :=
  (show Along (shift i m) j from shift_comm i j m).comp
    (hf.comp (show Along (shift i (-m)) j from shift_comm i j (-m)))

theorem Along.tile {f : Q → Q} {i j : Fin 3} (hf : Along f j) (hij : i ≠ j) :
    Along (tile f i) j := by
  intro n p
  change Submission.Obl.Piccirillo__nestedBallAnnulusChart.copy f i ⌊(shift j n p).2 i⌋ (shift j n p) = _
  rw [shift_other hij]
  exact hf.copy i _ n p

theorem wrap_preserves_period {a : Family} (ha : a.Based) {i j : Fin 3}
    (hij : i ≠ j) (hp : a.PeriodicIn j) : (wrap a ha i).PeriodicIn j := by
  have hh : (shifted a i 1).PeriodicIn j := ⟨hp.1.copy i _,hp.2.copy i _⟩
  let k := Family.ofHomeo (stretchIn i) (fun _ => rfl)
  have hk : k.PeriodicIn j := by
    constructor <;> intro n p <;> ext l
    · rfl
    · by_cases hl : l = i <;> simp [k, Family.ofHomeo, stretchIn, hl, hij, shift]
    · rfl
    · by_cases hl : l = i <;> simp [k, Family.ofHomeo, stretchIn, hl, hij, shift]
  have hs : (seam a i).PeriodicIn j := (((hp.trans hk).trans hh.symm).trans hk.symm).trans hh
  exact ⟨hs.1.tile hij, hs.2.tile hij⟩

end
end Submission.Obl.Piccirillo__nestedBallAnnulusChart
