-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowCodes.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowChart

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped Classical

/-- Select an actual pin code on each incidence edge. Its occupied bins are
bounded by the original pin codes in that column. -/
theorem choose_pin_codes {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (U : Finset X) (J : Finset ι) (p : ι → Plane) (pin : ι → X → Prop)
    (col hc : X → ℝ) (I : Finset ℝ) {δ F : ℝ}
    (hclose : ∀ j ∈ J, ∀ x ∈ U, pin j x → |p j 0 * col x + p j 1 - hc x| ≤ δ)
    (hcount : ∀ y ∈ I,
      (((U.filter (fun x => col x = y)).image hc).card : ℝ) ≤ F) :
    ∃ code : ℝ → ι → ℝ,
      (∀ y ∈ I, ∀ j ∈ J, (∃ x ∈ U, pin j x ∧ col x = y) →
        |p j 0 * y + p j 1 - code y j| ≤ δ) ∧
      ∀ y ∈ I,
        (((J.filter (fun j => ∃ x ∈ U, pin j x ∧ col x = y)).image
          (fun j => ⌊code y j / δ⌋)).card : ℝ) ≤ F := by
  classical
  let code (y : ℝ) (j : ι) : ℝ :=
    if h : ∃ x ∈ U, pin j x ∧ col x = y then hc h.choose else 0
  have hcode : ∀ y j, (∃ x ∈ U, pin j x ∧ col x = y) →
      ∃ x ∈ U, pin j x ∧ col x = y ∧ code y j = hc x := by
    intro y j h
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2, ?_⟩
    simp only [code, dite_eq_left h]
  refine ⟨code, ?_, ?_⟩
  · intro y _ j hj hrel
    obtain ⟨x, hx, hp, hxy, hxc⟩ := hcode y j hrel
    rw [hxc, ← hxy]
    exact hclose j hj x hx hp
  · intro y hy
    have hsub : (J.filter (fun j => ∃ x ∈ U, pin j x ∧ col x = y)).image
        (fun j => ⌊code y j / δ⌋) ⊆
        (((U.filter (fun x => col x = y)).image hc).image (fun z => ⌊z / δ⌋)) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, hx, hp, hxy, hxc⟩ := hcode y j (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨hc x,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, rfl⟩, by rw [hxc]⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((Nat.cast_le.mpr Finset.card_image_le).trans (hcount y hy))

/-- Euclidean coordinates for the actual two-parameter window chart. -/
noncomputable def windowParameter (r : ℝ) (n h : ℕ) (T j : Plane × Plane) : Plane :=
  !₂[(windowLineChart r n h T j).1, (windowLineChart r n h T j).2]

/-- Minimum pin degree constructs actual codes in every original column,
with the exact `8 #J / M` budget supplied by column packing. -/
theorem Config.window_codes {r s θ ε₀ ε κ : ℝ} {n : ℕ} {P : Finset Plane}
    {D S J₀ : Finset (Plane × Plane)} {cls : Plane × Plane → Plane × Plane}
    {J₁ : ℕ → Finset (Plane × Plane)} {tb : ℕ → Plane × Plane → Plane × Plane}
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a)
    (hρ : palScale r n h ≤ 1 / 2) (hsquare : palScale r n h ^ 2 ≤ palScale r n a)
    {T : Plane × Plane} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {M : ℝ} (hM : 0 < M)
    (hdeg : ∀ x ∈ windowPins S cls tb a h T,
      M ≤ (((windowLines S cls tb a h T).filter
        (fun j => windowPin S cls tb a h T j x)).card : ℝ)) :
    let δ := tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2)
    let col := tubeCol (tubeAxis T) (palScale r n h / 2)
    let I := (windowPins S cls tb a h T).image col
    ∃ code : ℝ → (Plane × Plane) → ℝ,
      (∀ y ∈ I, ∀ j ∈ windowLines S cls tb a h T,
        (∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T j x ∧ col x = y) →
        |windowParameter r n h T j 0 * y + windowParameter r n h T j 1 - code y j| ≤ δ) ∧
      ∀ y ∈ I,
        ((((windowLines S cls tb a h T).filter
          (fun j => ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T j x ∧ col x = y)).image
          (fun j => ⌊code y j / δ⌋)).card : ℝ) ≤ 8 * (windowLines S cls tb a h T).card / M := by
  classical
  dsimp only
  let ρ := palScale r n h
  let R := palScale r n a
  let J := windowLines S cls tb a h T
  let U := windowPins S cls tb a h T
  let v := tubeAxis T
  let cT := (lineChart v T).1
  let aT := (lineChart v T).2
  let col := tubeCol v (ρ / 2)
  let hc := tubeCode v cT aT (4 * (16 * ρ)) ((27 * R) / (2 * (16 * ρ))) (ρ / 2)
  have hρ0 : 0 < ρ := palScale_pos H.fail.r_pos h
  have hR0 : 0 < R := palScale_pos H.fail.r_pos a
  have hlam : 0 < 4 * (16 * ρ) := by positivity
  obtain ⟨hT2, hT4, _, _, _, hchartsep⟩ := H.window_chart ha hh hrδ hρ hsquare hT
  have hv : ‖v‖ = 1 := tubeAxis_norm hT2
  obtain ⟨hgeo, hsep, hpin, _⟩ := window_geometry H ha hh hrδ T
  have hframe : ∀ j ∈ J,
      1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
      |(lineChart v j).1| ≤ 16 * ρ := by
    intro j hj
    obtain ⟨hj2, _, hoff, hang⟩ := hgeo j hj
    obtain ⟨htrans, hslope, _⟩ := near_tube_chart hT2 hT4 hj2 hρ hlam hoff hang
    exact ⟨htrans, hslope.trans (by linarith)⟩
  have hinj : Set.InjOn (lineChart v) (↑J : Set (Plane × Plane)) := by
    intro j hj j' hj' heq
    by_contra hne
    have hh := lineChart_separated hv (hgeo j hj).1 (hgeo j' hj').1 (hgeo j' hj').2.1
      (hframe j hj).1 (hframe j' hj').1 (hsep j hj j' hj' hne)
    rw [heq, dist_self] at hh
    linarith
  have hscale : 4 * (16 * ρ) * (ρ / 2) ≤ 2 * (27 * R) := by
    nlinarith only [hsquare]
  apply choose_pin_codes U J (windowParameter r n h T) (windowPin S cls tb a h T) col hc
    (U.image col)
  · intro j hj x hx hjx
    have hh := tubeLine_meets hv hlam (by positivity : 0 ≤ ρ / 2) (hframe j hj).1
      (hframe j hj).2 (hpin j hj x hx hjx) col (tubeCol_close v (by positivity) x) hc
      (tubeCode_close v hlam (by positivity) x)
    simpa only [windowParameter, windowLineChart, lineHeight, hc, col, v, cT, aT,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, tubeTol, R, ρ, mul_comm, add_comm] using hh
  · intro y _
    have hh := column_codes_card (cT := cT) (aT := aT) hv (by positivity : 0 < 27 * R)
      (by positivity : 0 < 16 * ρ) (by positivity : 0 < ρ / 2) hM hscale J U
      (windowPin S cls tb a h T) hframe hpin hdeg hinj y
    rw [le_div_iff₀ hM]
    nlinarith only [hh]

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
