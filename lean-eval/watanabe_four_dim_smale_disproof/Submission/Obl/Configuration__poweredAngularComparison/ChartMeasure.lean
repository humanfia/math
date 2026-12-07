import Submission.Obl.Configuration__poweredAngularComparison.ChartCover
import Submission.Lib.GraphCutoffFlux

/-! The ordered gap charts cover almost all of the Cartesian configuration cylinder. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib.GraphCutoffFlux
open scoped BigOperators ContDiff Topology

noncomputable section

private theorem partialSum_steps (a : Fin 5 → ℝ) (i : Fin 5) :
    partialSum (fun k ↦ a k.succ - a k.castSucc) i = a i - a 0 := by
  induction i using Fin.induction with
  | zero => simp [partialSum]
  | succ k ih => linarith [prefix_step (fun l ↦ a l.succ - a l.castSucc) k]

private theorem level_of_div (a : Fin 17 → ℝ) (ha : ∀ j, 0 < a j) (c : Fin 17)
    (hc : a c = 1) :
    ∀ j : Fin 17, level c j (fun k ↦ a k.castSucc / a k.succ) = a j := by
  let r (k : Fin 16) := a k.castSucc / a k.succ
  have hr (k) : 0 < r k := div_pos (ha _) (ha _)
  let f (j : Fin 17) := level c j r / a j
  have h (j : Fin 17) : f j = f 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      dsimp only [f]
      have he := level_ratio hr (Nat.le_succ k.val) c.val
      simp only [Fin.val_castSucc, Fin.val_succ, he, segment_step]
      dsimp [r]
      field_simp [(ha k.succ).ne', (ha k.castSucc).ne']
  have he : f c = 1 := by simp [f, hc, level_self]
  intro j
  have he' := (h j).trans ((h c).symm.trans he)
  exact (div_eq_one_iff_eq (ha j).ne').mp he'

/-- Sort the vertex coordinates on each axis. Sort the resulting gaps together
with the distinguished length one. Consecutive ratios in the second sort give
an inverse of the position map. -/
theorem exists_positions (z : Fin 4 → Fin 5 → ℝ) (h0 : ∀ d, z d 0 = 0)
    (hi : ∀ d, Function.Injective (z d)) :
    ∃ (O : Order) (r : Ratios), (∀ k, 0 < r k ∧ r k ≤ 1) ∧
      ∀ v d, position O v r d = z d v := by
  classical
  let sorted (d : Fin 4) := Tuple.sort (z d)
  let a (d : Fin 4) := z d ∘ sorted d
  have ha (d) : StrictMono (a d) :=
    (Tuple.monotone_sort (z d)).strictMono_of_injective ((hi d).comp (sorted d).injective)
  let b : Option Gap → ℝ := fun
    | none => 1
    | some (d,k) => a d k.succ - a d k.castSucc
  have hb (j) : 0 < b j := by
    cases j with
    | none => exact zero_lt_one
    | some g => exact sub_pos.mpr (ha g.1 Fin.castSucc_lt_succ)
  let e : Option Gap ≃ Fin 17 := Fintype.equivFinOfCardEq (by simp [Gap])
  let σ := Tuple.sort (b ∘ e.symm)
  let O : Order := ⟨fun d ↦ (sorted d).symm, e.trans σ.symm⟩
  let a' (j : Fin 17) := b (O.rank.symm j)
  have hmono : Monotone a' := Tuple.monotone_sort (b ∘ e.symm)
  have hpos (j : Fin 17) := hb (O.rank.symm j)
  let r (k : Fin 16) := a' k.castSucc / a' k.succ
  have hc : a' (O.rank none) = 1 := by simp [a', b]
  have hsize (g : Gap) : gapSize O g r = b (some g) := by
    rw [gapSize, level_of_div a' hpos (O.rank none) hc]
    simp [a']
  refine ⟨O, r, fun k ↦ ⟨div_pos (hpos _) (hpos _),
    (div_le_one (hpos _)).mpr (hmono Fin.castSucc_lt_succ.le)⟩, ?_⟩
  intro v d
  change partialSum _ _ - partialSum _ _ = _
  simp only [hsize]
  change partialSum (fun k ↦ a d k.succ - a d k.castSucc) ((sorted d).symm v) -
    partialSum (fun k ↦ a d k.succ - a d k.castSucc) ((sorted d).symm 0) = _
  rw [partialSum_steps (a d), partialSum_steps (a d)]
  simp [a, h0]

def axis (m : ℕ) (x : Coords (m+16)) (d : Fin 4) : Fin 5 → ℝ :=
  Fin.cons 0 fun v ↦ x (Fin.natAdd m (finProdFinEquiv (v,d)))

theorem axis_injective {m : ℕ} {x : Coords (m+16)} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (d : Fin 4) : Function.Injective (axis m x d) := by
  intro v w
  cases v using Fin.cases <;> cases w using Fin.cases
  · simp
  · simp [axis, (hn _).symm]
  · simp [axis, hn]
  · intro h
    simp only [axis, Fin.cons_succ] at h
    simpa using hx h

/-- Endpoints and the cylinder use the same spatial sectors, with two or
three independent parameters in the open unit interval. Ratios lie in (0,2),
which includes the possible value one for equal positive gaps. -/
def upper (m : ℕ) : Coords (m+16) := Fin.append (fun _ ↦ 1) (fun _ ↦ 2)
def box (m : ℕ) : Set (Coords (m+16)) := openBox 0 (upper m)
def domain (m : ℕ) : Set (Coords (m+16)) := {x | ∀ i, front m x i ∈ Ioo 0 1}

theorem mem_box {m : ℕ} {x : Coords (m+16)} :
    x ∈ box m ↔ x ∈ domain m ∧ ∀ i, ratios m x i ∈ Ioo 0 2 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨ha,hb⟩ i _ ↦ ?_⟩
  · simpa [upper, front] using h (i.castAdd 16) trivial
  · simpa [upper, ratios] using h (i.natAdd m) trivial
  · cases i using Fin.addCases with
    | left i => simpa [upper, front] using ha i
    | right i => simpa [upper, ratios] using hb i

theorem chart_cover {m : ℕ} {y : Coords (m+16)} (hy : y ∈ domain m)
    (hi : ∀ d, Function.Injective (axis m y d)) : ∃ O, y ∈ chart m O '' box m := by
  obtain ⟨O,r,hr,he⟩ := exists_positions (axis m y) (fun _ ↦ rfl) hi
  let x := Fin.append (front m y) r
  have hf : front m x = front m y := funext fun i ↦ Fin.append_left .. 
  have hs : ratios m x = r := funext fun i ↦ Fin.append_right ..
  refine ⟨O, x, mem_box.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [hf]; exact hy i
  · rw [hs]; exact ⟨(hr i).1, (hr i).2.trans_lt (by norm_num)⟩
  · funext j
    cases j using Fin.addCases with
    | left i => exact (chart_front m O x i).trans (congrFun hf i)
    | right j =>
      obtain ⟨⟨v,d⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective j
      rw [chart_spatial, hs, he]
      rfl

private theorem ae_ne_zero_of_linear {n : ℕ} (L : Coords n →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∀ᵐ x : Coords n, L x ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  exact Measure.addHaar_submodule volume L.ker (mt LinearMap.ker_eq_top.mp hL)

theorem ae_generic (n : ℕ) : ∀ᵐ x : Coords n, (∀ i, x i ≠ 0) ∧ Function.Injective x := by
  let e (i : Fin n) : Coords n →ₗ[ℝ] ℝ := LinearMap.proj i
  have hn (i : Fin n) : ∀ᵐ x : Coords n, x i ≠ 0 := by
    apply ae_ne_zero_of_linear (e i)
    intro h
    have h1 := LinearMap.congr_fun h (Pi.single i 1)
    simp [e] at h1
  have hi (i j : Fin n) : ∀ᵐ x : Coords n, x i = x j → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ ↦ he
    have hne : e i - e j ≠ 0 := by
      intro h
      have h1 := LinearMap.congr_fun h (Pi.single i 1)
      simp [e, Ne.symm he] at h1
    filter_upwards [ae_ne_zero_of_linear (e i - e j) hne] with x hx h
    exact (hx (sub_eq_zero.mpr h)).elim
  filter_upwards [ae_all_iff.mpr hn, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hi i)] with x hx ht
  exact ⟨hx, fun {_ _} h ↦ ht _ _ h⟩

theorem ae_chart_cover (m : ℕ) :
    ∀ᵐ y : Coords (m+16), y ∈ domain m → ∃ O, y ∈ chart m O '' box m := by
  filter_upwards [ae_generic (m+16)] with y h hy
  exact chart_cover hy (axis_injective h.2 h.1)

theorem box_isOpen (m : ℕ) : IsOpen (box m) :=
  isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)

theorem chart_image_measurable (m : ℕ) (O : Order) :
    MeasurableSet (chart m O '' box m) := by
  apply (box_isOpen m).measurableSet.image_of_continuousOn_injOn
  · exact fun x hx ↦ (smoothAt_chart m O (fun i ↦ (mem_box.mp hx |>.2 i).1)).continuousAt.continuousWithinAt
  · apply (chart_injOn m O).mono
    intro x hx i
    exact ((mem_box.mp hx).2 i).1

theorem finite_orders : Finite Order := Finite.of_injective (fun O : Order ↦ (O.place, O.rank))
  (by rintro ⟨p, r⟩ ⟨q, s⟩ h; simpa using h)

local instance : Finite Order := finite_orders

def orders : Finset Order := letI := Fintype.ofFinite Order; Finset.univ

@[simp] theorem mem_orders (O : Order) : O ∈ orders := by simp [orders]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
