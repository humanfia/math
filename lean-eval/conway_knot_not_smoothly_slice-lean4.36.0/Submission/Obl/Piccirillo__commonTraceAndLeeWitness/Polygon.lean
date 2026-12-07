import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.RoundFamily

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open LeanEval.KnotTheory Set Filter Function
open scoped Topology ContDiff

noncomputable section

private theorem length_pos (P : PLKnot) : 0 < P.vertices.length := by
  have := P.three_le
  omega

/-- Extend the vertex indexing cyclically to all integer times. -/
def vertex (P : PLKnot) (i : ℤ) : R3 :=
  P.vertices[(i % (P.vertices.length : ℤ)).toNat]'(by
    have hn := length_pos P
    have := Int.emod_lt_of_pos i (Int.natCast_pos.mpr (length_pos P))
    omega)

theorem vertex_period (P : PLKnot) : Periodic (vertex P) (P.vertices.length : ℤ) := by
  intro i
  simp [vertex]

private theorem vertex_nat (P : PLKnot) (k : ℕ) :
    vertex P (k : ℤ) = P.vertices[k % P.vertices.length]'(Nat.mod_lt _ (length_pos P)) := by
  simp only [vertex, ← Int.natCast_mod, Int.toNat_natCast]

/-- Affine interpolation of a doubly infinite vertex list. -/
def edgePath (v : ℤ → R3) (t : ℝ) : R3 :=
  v ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (v (⌊t⌋ + 1) - v ⌊t⌋)

theorem edgePath_int (v : ℤ → R3) (i : ℤ) : edgePath v i = v i := by simp [edgePath]

theorem edgePath_period {v : ℤ → R3} {n : ℕ} (h : Periodic v (n : ℤ)) :
    Periodic (edgePath v) (n : ℝ) := by
  intro t
  simp only [edgePath, Int.floor_add_natCast, h _, Int.cast_add, Int.cast_natCast,
    add_sub_add_right_eq_sub]
  rw [add_right_comm, h _]

/-- Match the challenge parametrization on its defining half-open period. -/
theorem edgePath_eq_plCurve (P : PLKnot) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) P.vertices.length) :
    edgePath (vertex P) t = plCurve P.vertices t := by
  have hn := length_pos P
  have hn' : (0 : ℝ) < P.vertices.length := by exact_mod_cast hn
  have hdiv : ⌊t / (P.vertices.length : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn'.le, (div_lt_one hn').mpr ht.2⟩
  let k := ⌊t⌋.toNat
  have hk : (k : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)
  delta plCurve
  simp only [hn.ne', dite_false, hdiv, Int.cast_zero, mul_zero, sub_zero]
  change edgePath (vertex P) t = (1 - (t - (k : ℝ))) • _ + (t - (k : ℝ)) • _
  conv_lhs => rw [edgePath, ← hk, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, vertex_nat, vertex_nat]
  push_cast
  module

/-- The actual germ at an integer breakpoint includes both incident segments. -/
theorem edgePath_corner (v : ℤ → R3) (i : ℤ) :
    edgePath v =ᶠ[𝓝 (i : ℝ)] (fun t =>
      corner (v i) (v i - v (i - 1)) (v (i + 1) - v i) (t - i)) := by
  filter_upwards [Ioo_mem_nhds (show (i : ℝ) - 1 < i by linarith)
    (show (i : ℝ) < i + 1 by linarith)] with t ht
  by_cases h : (i : ℝ) ≤ t
  · rw [edgePath, Int.floor_eq_iff.mpr ⟨h, ht.2⟩, corner_of_nonneg _ _ _ (sub_nonneg.mpr h)]
  · have hi : ⌊t⌋ = i - 1 := Int.floor_eq_iff.mpr (by
      push_cast
      exact ⟨ht.1.le, by linarith only [lt_of_not_ge h]⟩)
    rw [edgePath, hi, sub_add_cancel, corner_of_nonpos _ _ _ (sub_nonpos.mpr (le_of_not_ge h))]
    push_cast
    module

private theorem edgePath_open_edge (v : ℤ → R3) {s : ℝ} (hs : (⌊s⌋ : ℝ) < s) :
    edgePath v =ᶠ[𝓝 s] (fun t => v ⌊s⌋ + (t - (⌊s⌋ : ℝ)) • (v (⌊s⌋ + 1) - v ⌊s⌋)) := by
  filter_upwards [Ioo_mem_nhds hs (Int.lt_floor_add_one s)] with t ht
  simp only [edgePath, Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]

theorem continuous_edgePath (v : ℤ → R3) : Continuous (edgePath v) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rcases (Int.floor_le s).lt_or_eq with hs | hs
  · apply ContinuousAt.congr (f := fun t => _) _ (edgePath_open_edge v hs).symm
    fun_prop
  · rw [← hs]
    apply ContinuousAt.congr _ (edgePath_corner v ⌊s⌋).symm
    unfold corner
    fun_prop

private theorem regularAt_open_edge (v : ℤ → R3) {t : ℝ} (ht : (⌊t⌋ : ℝ) < t)
    (hreg : v (⌊t⌋ + 1) - v ⌊t⌋ ≠ 0) : regularAt (edgePath v) t := by
  apply regularAt_congr (edgePath_open_edge v ht)
  refine ⟨by fun_prop, ?_⟩
  have h := ((((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).smul_const
    (v (⌊t⌋ + 1) - v ⌊t⌋)).const_add (v ⌊t⌋)).deriv
  simpa only [one_smul, id_eq] using h.trans_ne (by simpa using hreg)

/-- Package a regular periodic smoothing into the challenge's period convention.
An inverse ambient isotopy takes the smooth curve back onto the PL image. -/
private theorem representative_of_rounding (P : PLKnot) (hs : P.IsSimple)
    (H : TopAmbientIsotopy)
    (hH : ∀ t ∈ Icc (0 : ℝ) P.vertices.length, regularAt (H.H 1 ∘ edgePath (vertex P)) t) :
    ∃ K : Knot, P.HasSmoothRepresentative K := by
  let n : ℝ := P.vertices.length
  have hn : 0 < n := by dsimp [n]; exact_mod_cast length_pos P
  let p := edgePath (vertex P)
  let q := H.H 1 ∘ p
  have hp : Periodic p n := edgePath_period (vertex_period P)
  have hq : Periodic q n := hp.comp _
  have hreg (s : ℝ) : regularAt q s := by
    let k := toIcoDiv hn 0 s
    have hmem : s - (k : ℝ) * n ∈ Ico 0 n := by
      simpa only [toIcoMod, zsmul_eq_mul, zero_add] using toIcoMod_mem_Ico hn 0 s
    have heq : q =ᶠ[𝓝 s] q ∘ (fun u => u - (k : ℝ) * n) :=
      Eventually.of_forall fun u => (hq.sub_int_mul_eq k).symm
    exact regularAt_congr heq (regularAt_comp (g := fun u => u - (k : ℝ) * n)
      (hH _ ⟨hmem.1, hmem.2.le⟩) (contDiffAt_id.sub contDiffAt_const) (by simp))
  let v := n / (2 * Real.pi)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvn : v * (2 * Real.pi) = n := div_mul_cancel₀ _ (by positivity)
  let f := q ∘ (fun t : ℝ => v * t)
  have hf (t : ℝ) : regularAt f t := regularAt_comp (hreg _)
    (g := fun t => v * t) (by fun_prop) (by simpa using hv.ne')
  have hmap {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) : v * t ∈ Ico 0 n :=
    ⟨mul_nonneg hv.le ht.1, (mul_lt_mul_of_pos_left ht.2 hv).trans_eq hvn⟩
  let K : Knot := {
    curve := f
    smooth := contDiff_iff_contDiffAt.mpr fun t => (hf t).1
    periodic := fun t => by change q (v * (t + _)) = q (v * t); rw [mul_add, hvn, hq]
    injOn := by
      intro s hs' t ht' heq
      apply mul_left_cancel₀ hv.ne' (hs _ _ (hmap hs') (hmap ht') ?_)
      rw [← edgePath_eq_plCurve P (hmap hs'), ← edgePath_eq_plCurve P (hmap ht')]
      exact (show LeftInverse (H.Hinv 1) (H.H 1) from H.inv_left 1).injective heq
    immersion := fun t => (hf t).2
  }
  refine ⟨K, inverseIsotopy H, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    let t' := toIcoMod hn 0 (v * t)
    have ht' : t' ∈ Ico 0 n := toIcoMod_mem_Ico' hn _
    refine ⟨t', ht', ?_⟩
    rw [← edgePath_eq_plCurve P ht']
    change p (v * t - _ • n) = H.Hinv 1 (H.H 1 (p (v * t)))
    rw [hp.sub_zsmul_eq, H.inv_left]
  · rintro ⟨s, hs', rfl⟩
    refine ⟨K.curve (s / v), ⟨_, rfl⟩, ?_⟩
    change H.Hinv 1 (H.H 1 (p (v * (s / v)))) = _
    rw [H.inv_left, show v * (s / v) = s by field_simp]
    exact edgePath_eq_plCurve P hs'

/-- A spatial linear coordinate increases with speed one on both edges at a vertex. -/
def hasHeight (P : PLKnot) (i : ℤ) : Prop :=
  ∃ L : R3 →L[ℝ] ℝ, L (vertex P i - vertex P (i - 1)) = 1 ∧
    L (vertex P (i + 1) - vertex P i) = 1

/-- Criterion for rounding a simple closed polygon. The finitely many height
functionals are real linear equations in the listed vertex coordinates. -/
theorem representative_of_heights (P : PLKnot) (hs : P.IsSimple)
    (hL : ∀ i : Fin P.vertices.length, hasHeight P i.val) :
    ∃ K : Knot, P.HasSmoothRepresentative K := by
  classical
  let n := P.vertices.length
  let p := edgePath (vertex P)
  let S := Finset.univ.image (fun i : Fin n => vertex P i.val)
  have hn : (0 : ℝ) < n := by exact_mod_cast length_pos P
  have hp := edgePath_period (vertex_period P)
  have hinj : InjOn p (Ico 0 (n : ℝ)) := by
    intro t ht u hu heq
    apply hs _ _ ht hu
    rwa [← edgePath_eq_plCurve P ht, ← edgePath_eq_plCurve P hu]
  have htime (i : Fin n) : (i.val : ℝ) ∈ Ico 0 (n : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast i.isLt⟩
  have hS (i : Fin n) : vertex P i.val ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨H, hH⟩ := round_finitely_many (D := Icc 0 (n : ℝ)) isCompact_Icc
    S p (continuous_edgePath _) (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨L, ha, hb⟩ := hL i
      refine ⟨_, _, L, ha, hb, ?_⟩
      intro t ht heq
      have hvi : p (i.val : ℝ) = vertex P i.val := by
        simpa [p] using edgePath_int (vertex P) (i.val : ℤ)
      rcases ht.2.lt_or_eq with ht' | rfl
      · have he := hinj ⟨ht.1, ht'⟩ (htime i) (heq.trans hvi.symm)
        rw [he]
        simpa using edgePath_corner (vertex P) (i.val : ℤ)
      · have h0 : p 0 = vertex P i.val := by
          rw [← heq]
          exact (by simpa [p, n] using hp 0 : p n = p 0).symm
        have he := hinj ⟨le_rfl, hn⟩ (htime i) (h0.trans hvi.symm)
        have hi0 : i.val = 0 := by exact_mod_cast he.symm
        simp only [hi0, Nat.cast_zero, zero_add, zero_sub] 
        have hmod (k : ℤ) : vertex P (k + n) = vertex P k := vertex_period P k
        have hmod0 : vertex P (n : ℤ) = vertex P 0 := by simpa using hmod 0
        have hmod1 : vertex P ((n : ℤ) + 1) = vertex P 1 := by simpa [add_comm] using hmod 1
        have hmodm : vertex P ((n : ℤ) - 1) = vertex P (-1) := by
          simpa [sub_eq_add_neg, add_comm] using hmod (-1)
        simpa only [Int.cast_natCast, hmod0, hmod1, hmodm] using
          edgePath_corner (vertex P) (n : ℤ)) (by
      intro t ht hnot
      have he : t < n := ht.2.lt_of_ne (by
        rintro rfl
        have h0 : p n = vertex P 0 := by simpa [p, n, edgePath] using hp 0
        exact hnot (h0 ▸ hS (⟨0, length_pos P⟩ : Fin n)))
      let k := ⌊t⌋.toNat
      have hk : (k : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)
      have hkn : k < n := by
        have : (k : ℝ) < n := by
          rw [← Int.cast_natCast (n := k), hk]
          exact (Int.floor_le _).trans_lt he
        exact_mod_cast this
      let i : Fin n := ⟨k, hkn⟩
      have hne : (⌊t⌋ : ℝ) ≠ t := by
        intro heq
        apply hnot
        change edgePath _ t ∈ S
        rw [← heq, edgePath_int, ← hk]
        exact hS i
      obtain ⟨L, _, hb⟩ := hL i
      apply regularAt_open_edge _ ((Int.floor_le _).lt_of_ne hne)
      intro hz
      change L (vertex P ((k : ℤ) + 1) - vertex P k) = 1 at hb
      simp [hk, hz] at hb)
  exact representative_of_rounding P hs H hH

end
end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
