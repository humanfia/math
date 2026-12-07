/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/SourceJointSupport.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/SourceJointSupport.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/SourceJointSupport.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.FineOscillation
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.DescendantBoxes
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.AffineBase
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.PathReferences
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.PhysicalSupportCount

/-!
# The joint support of a capacity source

The incidences of a capacity source (packet `b`, old packet `o`) are coded by their affine base
in `b`'s frame, `(t, 2^{-T_b} Q_b⁻¹ (y - c_b - t u_b))`, at a base mesh `bm`, and by the old test
`R_o` at a signal mesh `width`. Every incidence of the source lies in a descendant `d` of `b` at
the support level `lev b + n`; within one descendant the affine bases stay in a box of side
`K 2^{T_b} / 2^{T_d}` (`descendant_frame_close`), and within one base cell and one sign of
`∂₃ R_d` the old test moves by at most `(1 + 6 κ³ + 18 κ⁵) mesh(r_d)` (`entry_oscillation`).
The adapted o204 count `actual_packet_graph_cover` then bounds the occupied joint codes by the
profile increment of the descendants.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_clean_cover_graph_atlas Submission.Lib.K4XInterface
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

/-- The intercept of a line in a packet frame, scaled by `2^{-T}`: time `0`, space
`2^{-T} Q⁻¹ (y(0) - c)`. -/
def frameIntercept (T : ℕ) (c u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) (l : Line) : Base :=
  WithLp.toLp 2 ![0, ((2 : ℝ) ^ T)⁻¹ * zc Q c u l 0 0, ((2 : ℝ) ^ T)⁻¹ * zc Q c u l 0 1]

/-- The velocity of a line in a packet frame, scaled by `2^{-T}`. -/
def frameVelocity (T : ℕ) (u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) (l : Line) : Plane :=
  ((2 : ℝ) ^ T)⁻¹ • Matrix.toEuclideanLin Q⁻¹ (gv l - u)

theorem zc_eq_add (Q : Matrix (Fin 2) (Fin 2) ℝ) (c u : Plane) (l : Line) (t : ℝ) :
    zc Q c u l t = zc Q c u l 0 + t • Matrix.toEuclideanLin Q⁻¹ (gv l - u) := by
  unfold zc
  rw [gy_offset_eq l c u 0 t, map_add, map_smul, sub_zero]

/-- The affine base of an incidence in a packet frame. -/
theorem affineBase_frame (T : ℕ) (c u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Event) :
    affineBase (frameIntercept T c u Q) (frameVelocity T u Q) x =
      ![x.2, ((2 : ℝ) ^ T)⁻¹ * zc Q c u x.1 x.2 0, ((2 : ℝ) ^ T)⁻¹ * zc Q c u x.1 x.2 1] := by
  funext i
  rw [zc_eq_add Q c u x.1 x.2]
  fin_cases i <;> simp [affineBase, frameIntercept, frameVelocity] <;> ring

/-- The planar position of a line from its frame coordinate. -/
theorem gy_eq_frame {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) (c u : Plane) (l : Line)
    (t : ℝ) : gy l t = c + t • u + Matrix.toEuclideanLin Q (zc Q c u l t) := by
  unfold zc
  rw [Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel Q hQ]
  abel

lemma norm_le_abs_add_abs (w : Plane) : ‖w‖ ≤ |w 0| + |w 1| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1)),
    sq_abs (w 0), sq_abs (w 1)]

lemma abs_apply_le_norm (w : Plane) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w i
  simpa [Real.norm_eq_abs] using this


lemma abs_sub_lt_of_floor_eq {a c bm : ℝ} (hbm : 0 < bm) (h : ⌊a / bm⌋ = ⌊c / bm⌋) :
    |a - c| < bm := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : a - c = bm * (a / bm - c / bm) := by field_simp
  rw [h2, abs_mul, abs_of_pos hbm]
  calc bm * |a / bm - c / bm| < bm * 1 := mul_lt_mul_of_pos_left h1 hbm
    _ = bm := mul_one bm

lemma jointCode_eq_pointCode {bm width : ℝ} (hbm : 0 < bm) (hwidth : 0 < width)
    (z : Fin 3 → ℝ) (w : ℝ) :
    jointCode bm width z w = pointCode bm z ((bm / width) * w) := by
  unfold jointCode pointCode
  congr 2
  field_simp

/-- Times of a block lie in the unit interval. -/
lemma block_unit {j T : ℕ} (hj : j < 2 ^ T) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / (2 : ℝ) ^ T) (((j : ℝ) + 1) / (2 : ℝ) ^ T)) : 0 ≤ t ∧ t ≤ 1 := by
  have hT : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
  rw [div_le_one hT]
  have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast hj
  push_cast at this
  exact this

/-- Graph points of bounded lines at unit times are bounded. -/
lemma graphPoint_bound {l : Line} {t M : ℝ} (hM : 1 ≤ M) (hl : ∀ e, |l.2 e| ≤ M) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : ∀ i, |Analytic.graphPoint l t i| ≤ 2 * M := by
  have hlt : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a + t * b| ≤ 2 * M := by
    intro a b ha hb
    calc |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
      _ = |a| + t * |b| := by rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ M + 1 * M := by gcongr
      _ = 2 * M := by ring
  intro i
  fin_cases i
  · simp only [Analytic.graphPoint]
    simp
    rw [abs_of_nonneg ht0]; linarith
  · simp only [Analytic.graphPoint]; simpa using hlt _ _ (hl 0) (hl 3)
  · simp only [Analytic.graphPoint]; simpa using hlt _ _ (hl 1) (hl 4)
  · simp only [Analytic.graphPoint]; simpa using hlt _ _ (hl 2) (hl 5)

/-- Incidences in one base cell of a packet frame are physically close. -/
lemma physical_close_of_code {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.det ≠ 0) {c u : Plane}
    {Tb : ℕ} {κ M bm : ℝ} (hQs : (∑ e : Fin 2, ∑ e' : Fin 2, |Q e e'|) ≤ κ / (2 : ℝ) ^ Tb)
    (hu : ‖u‖ ≤ M) (hbm : 0 < bm) {x y : Event}
    (hcode : baseCode bm (affineBase (frameIntercept Tb c u Q) (frameVelocity Tb u Q) x) =
      baseCode bm (affineBase (frameIntercept Tb c u Q) (frameVelocity Tb u Q) y)) :
    ∀ i : Fin 3, |Analytic.graphPoint x.1 x.2 i.castSucc - Analytic.graphPoint y.1 y.2 i.castSucc| ≤
      bm * (M + 2 * κ + 1) := by
  have hT : (0 : ℝ) < (2 : ℝ) ^ Tb := by positivity
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  have hQs0 : 0 ≤ ∑ e : Fin 2, ∑ e' : Fin 2, |Q e e'| := by positivity
  have hκ : 0 ≤ κ := by
    have := hQs0.trans hQs
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hT))
  have hk : ∀ k : Fin 3, |affineBase (frameIntercept Tb c u Q) (frameVelocity Tb u Q) x k -
      affineBase (frameIntercept Tb c u Q) (frameVelocity Tb u Q) y k| < bm := by
    intro k
    apply abs_sub_lt_of_floor_eq hbm
    have := congrFun hcode k
    simpa [baseCode] using this
  rw [affineBase_frame, affineBase_frame] at hk
  have ht : |x.2 - y.2| < bm := by simpa using hk 0
  have hz0 : |zc Q c u x.1 x.2 0 - zc Q c u y.1 y.2 0| < (2 : ℝ) ^ Tb * bm := by
    have h : |((2 : ℝ) ^ Tb)⁻¹ * zc Q c u x.1 x.2 0 - ((2 : ℝ) ^ Tb)⁻¹ * zc Q c u y.1 y.2 0| < bm := by
      simpa using hk 1
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hT)] at h
    rwa [inv_mul_lt_iff₀ hT] at h
  have hz1 : |zc Q c u x.1 x.2 1 - zc Q c u y.1 y.2 1| < (2 : ℝ) ^ Tb * bm := by
    have h : |((2 : ℝ) ^ Tb)⁻¹ * zc Q c u x.1 x.2 1 - ((2 : ℝ) ^ Tb)⁻¹ * zc Q c u y.1 y.2 1| < bm := by
      simpa using hk 2
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hT)] at h
    rwa [inv_mul_lt_iff₀ hT] at h
  have hzn : ‖zc Q c u x.1 x.2 - zc Q c u y.1 y.2‖ ≤ 2 * ((2 : ℝ) ^ Tb * bm) := by
    refine (norm_le_abs_add_abs _).trans ?_
    simp only [PiLp.sub_apply]
    linarith
  have hgy : gy x.1 x.2 - gy y.1 y.2 = (x.2 - y.2) • u +
      Matrix.toEuclideanLin Q (zc Q c u x.1 x.2 - zc Q c u y.1 y.2) := by
    rw [gy_eq_frame hQ c u x.1 x.2, gy_eq_frame hQ c u y.1 y.2, map_sub, sub_smul]
    abel
  have hgyn : ‖gy x.1 x.2 - gy y.1 y.2‖ ≤ bm * (M + 2 * κ) := by
    rw [hgy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |x.2 - y.2| * ‖u‖ ≤ bm * M :=
      mul_le_mul ht.le hu (norm_nonneg _) hbm.le
    have h2 : ‖Matrix.toEuclideanLin Q (zc Q c u x.1 x.2 - zc Q c u y.1 y.2)‖ ≤ bm * (2 * κ) := by
      refine (norm_toEuclideanLin_le_sum _ _).trans ?_
      calc (∑ e : Fin 2, ∑ e' : Fin 2, |Q e e'|) * ‖zc Q c u x.1 x.2 - zc Q c u y.1 y.2‖
          ≤ (κ / (2 : ℝ) ^ Tb) * (2 * ((2 : ℝ) ^ Tb * bm)) :=
            mul_le_mul hQs hzn (norm_nonneg _) (by positivity)
        _ = bm * (2 * κ) := by field_simp
    linarith
  have hbm1 : bm ≤ bm * (M + 2 * κ + 1) := by nlinarith
  intro i
  fin_cases i
  · simp only [Analytic.graphPoint]
    simp
    exact ht.le.trans hbm1
  · have h := (abs_apply_le_norm (gy x.1 x.2 - gy y.1 y.2) 0).trans hgyn
    simp only [PiLp.sub_apply, gy, gx] at h
    simp only [Analytic.graphPoint]
    simp at h ⊢
    nlinarith
  · have h := (abs_apply_le_norm (gy x.1 x.2 - gy y.1 y.2) 1).trans hgyn
    simp only [PiLp.sub_apply, gy, gx] at h
    simp only [Analytic.graphPoint]
    simp at h ⊢
    nlinarith

section
variable {W : ℕ} {p : PathPackets W}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Line}
    {E : Fin W → Set Event} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ} {Mp Dp : ℕ} {σ : ℝ}
    {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ} {κ : ℝ}

/-- Iterated parents keep the world and contain the assignment and the incidences. -/
theorem PathPackets.iterate_parent (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ) :
    ∀ (n : ℕ) (d : Fin p.count), n ≤ p.level d →
      p.level (p.parent^[n] d) + n = p.level d ∧ p.world (p.parent^[n] d) = p.world d ∧
        p.assignment d ⊆ p.assignment (p.parent^[n] d) ∧
        p.incidence d ⊆ p.incidence (p.parent^[n] d)
  | 0, d, _ => by simp
  | n + 1, d, hn => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpar⟩ := hp.2.2.2.2.2.2.2 d
    obtain ⟨hl, hw, hA, hF, -⟩ := hpar (by omega)
    obtain ⟨hl', hw', hA', hF'⟩ := PathPackets.iterate_parent hp n (p.parent d) (by omega)
    rw [Function.iterate_succ_apply]
    exact ⟨by omega, hw'.trans hw, hA.trans hA', hF.trans hF'⟩

/-- Two packets of one level and world sharing an incidence strictly inside one block agree. -/
theorem PathPackets.eq_of_inner_time (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ)
    {a b : Fin p.count} (hlev : p.level a = p.level b) (hw : p.world a = p.world b) {x : Event}
    (hxa : x ∈ p.incidence a) (hxb : x ∈ p.incidence b)
    (hopen : (p.block b : ℝ) / (2 : ℝ) ^ T (p.level b) < x.2 ∧
      x.2 < ((p.block b : ℝ) + 1) / (2 : ℝ) ^ T (p.level b)) : a = b := by
  by_contra hne
  have hdisj := hp.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hFa, -⟩ := hp.2.2.2.2.2.2.2 a
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hFb, -⟩ := hp.2.2.2.2.2.2.2 b
  obtain ⟨-, hla, hta, -⟩ := hFa x hxa
  obtain ⟨-, hlb, -, -⟩ := hFb x hxb
  have hj : p.block a ≠ p.block b := by
    intro hj
    exact (Set.disjoint_left.mp (hdisj a b hne hlev hw hj)) hla hlb
  rw [hlev] at hta
  have hT : (0 : ℝ) < (2 : ℝ) ^ T (p.level b) := by positivity
  have h1 : (p.block a : ℝ) < (p.block b : ℝ) + 1 := by
    have := hta.1.trans_lt hopen.2
    exact (div_lt_div_iff_of_pos_right hT).mp this
  have h2 : (p.block b : ℝ) < (p.block a : ℝ) + 1 := by
    have := hopen.1.trans_le hta.2
    exact (div_lt_div_iff_of_pos_right hT).mp this
  have h1' : p.block a < p.block b + 1 := by exact_mod_cast h1
  have h2' : p.block b < p.block a + 1 := by exact_mod_cast h2
  exact hj (by omega)


/-- **The joint support of a capacity source.** The incidences of `S` (inside the capacity packet
`b` and the old packet `o`, strictly inside `b`'s block, terminal) occupy at most
`432 (2 R + 2) K³ κ² N^{Δf + Δnw + 2 δ₀ L} / bm³` joint codes (affine base in `b`'s frame at mesh
`bm`, old test `R_o` at mesh `width`), where `R = (1 + 6κ³ + 18κ⁵) mesh(r_{lev b + n}) / width` and
`K = 2^{-T_b} (2 κ³ N^{nw_b + δ₀ L} + 2 κ)`. -/
theorem PathPackets.source_joint_support
    (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ) (hN : 1 ≤ Nk)
    (b o : Fin p.count) (hwo : p.world o = p.world b) (hB : 0 < B (p.world b))
    (n : ℕ) (hn : p.level b + n < m)
    (S : Set Event) (hSb : S ⊆ p.incidence b) (hSo : S ⊆ p.incidence o)
    (hSopen : ∀ x ∈ S, (p.block b : ℝ) / (2 : ℝ) ^ T (p.level b) < x.2 ∧
      x.2 < ((p.block b : ℝ) + 1) / (2 : ℝ) ^ T (p.level b))
    (hSterm : ∀ x ∈ S, ∃ b', p.level b' = m - 1 ∧ p.world b' = p.world b ∧ x ∈ p.incidence b')
    {bm width : ℝ} (hbm : 0 < bm) (hwidth : 0 < width)
    (hmdo : mesh Nk (r (p.level b + n)) ≤ mesh Nk (r (p.level o)))
    (hresolve : bm ≤ ((2 : ℝ) ^ T (p.level b))⁻¹ *
      (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) *
        ((2 : ℝ) ^ T (p.level b) / (2 : ℝ) ^ T (p.level b + n)))
    (hδ1 : bm * (Nk ^ Mp + 2 * κ + 1) ≤ 1)
    (hsmall1 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤
      B (p.world b) / (2 * κ))
    (hsmall2 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤
      mesh Nk (r (p.level b + n))) :
    ∃ Sj : Finset (Fin 4 → ℤ),
      (Sj.card : ℝ) * bm ^ 3 ≤
        216 * 2 * (2 * ((1 + 6 * κ ^ 3 + 18 * κ ^ 5) * mesh Nk (r (p.level b + n)) / width) + 2) *
          (((2 : ℝ) ^ T (p.level b))⁻¹ *
            (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ)) ^ 3 *
          κ ^ 2 * Nk ^ ((f (r (p.level b + n)) - f (r (p.level b))) +
            (nw (p.level b + n) - nw (p.level b)) + 2 * (δ₀ * L)) ∧
      ∀ x ∈ S, jointCode bm width
        (affineBase (frameIntercept (T (p.level b)) (p.center b) (p.slope b) (p.frame b))
          (frameVelocity (T (p.level b)) (p.slope b) (p.frame b)) x)
        (eval (point x.1 x.2) (p.quad o)) ∈ Sj := by
  classical
  set pn : Narrowing.PathData W := ⟨r, T, nw, κ, p.count, p.level, p.parent, p.world, p.block,
    p.center, p.slope, p.frame, p.quad, p.assignment, p.incidence, p.terminalList⟩ with hpn
  have hpv : pn.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ := hp
  have hκ : 1 ≤ κ := hp.1
  have hκ0 : 0 < κ := by linarith
  have hNpos : 0 < Nk := by linarith
  have hNM : 1 ≤ Nk ^ Mp := one_le_pow₀ hN
  set md := mesh Nk (r (p.level b + n)) with hmd
  have hmdpos : 0 < md := by rw [hmd]; unfold mesh; positivity
  set Kb := ((2 : ℝ) ^ T (p.level b))⁻¹ *
    (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) with hKb
  have hNw : 0 < Nk ^ (nw (p.level b) + δ₀ * L) := Real.rpow_pos_of_pos hNpos _
  have hKb0 : 0 ≤ Kb := by positivity
  set Rr := (1 + 6 * κ ^ 3 + 18 * κ ^ 5) * md / width with hRr
  have hRr0 : 0 ≤ Rr := by positivity
  set Z : Event → Fin 3 → ℝ := fun x =>
    affineBase (frameIntercept (T (p.level b)) (p.center b) (p.slope b) (p.frame b))
      (frameVelocity (T (p.level b)) (p.slope b) (p.frame b)) x with hZ
  set sig : Event → ℝ := fun x => (bm / width) * eval (point x.1 x.2) (p.quad o) with hsig
  set Ent : Fin p.count → Fin 2 → Set Event := fun d e =>
    {x | x ∈ S ∧ x ∈ p.incidence d ∧
      (e = 0 ↔ 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d)))} with hEnt
  set cen : Fin p.count → Fin 2 → Fin 3 → ℝ := fun d e =>
    if h : (Ent d e).Nonempty then Z h.some else 0 with hcen
  -- descendants keep the world and sit inside `b`
  have hdesc : ∀ d, p.level d = p.level b + n ∧ p.parent^[n] d = b →
      p.world d = p.world b ∧ p.assignment d ⊆ p.assignment b ∧
        p.incidence d ⊆ p.incidence b := by
    intro d hd
    have h := PathPackets.iterate_parent hp n d (by omega)
    rw [hd.2] at h
    exact ⟨h.2.1.symm, h.2.2.1, h.2.2.2⟩
  -- chart facts of `b` and `o`
  obtain ⟨-, -, hdetb, hcub, -, hQb, -, -, -, -, -, -, -, -, -, hdetlob, -⟩ :=
    hp.2.2.2.2.2.2.2 b
  have hcb := (hp.2.2.2.2.2.2.2 b).2.2
  obtain ⟨-, -, -, -, -, -, hRo, hRoc, -, -, -, hAo, hFo, -⟩ := hp.2.2.2.2.2.2.2 o
  -- the inverse frame of `b`
  have hTb : (0 : ℝ) < (2 : ℝ) ^ T (p.level b) := by positivity
  have hdetb0 : 0 < |(p.frame b).det| := abs_pos.mpr hdetb
  have hinvdet : |(p.frame b).det|⁻¹ ≤
      (2 : ℝ) ^ T (p.level b) * (2 : ℝ) ^ T (p.level b) * Nk ^ (nw (p.level b) + δ₀ * L) := by
    have h4 : (4 : ℝ) ^ T (p.level b) = (2 : ℝ) ^ T (p.level b) * (2 : ℝ) ^ T (p.level b) := by
      rw [← mul_pow]; norm_num
    rw [h4, Real.rpow_neg hNpos.le] at hdetlob
    rw [inv_le_iff_one_le_mul₀ hdetb0]
    have := mul_le_mul_of_nonneg_right hdetlob hNw.le
    rw [inv_mul_cancel₀ hNw.ne'] at this
    calc (1 : ℝ) ≤ |(p.frame b).det| * ((2 : ℝ) ^ T (p.level b) * (2 : ℝ) ^ T (p.level b)) *
          Nk ^ (nw (p.level b) + δ₀ * L) := this
      _ = _ := by ring
  have hinvsum : (∑ e : Fin 2, ∑ e' : Fin 2, |(p.frame b)⁻¹ e e'|) ≤
      κ * (2 : ℝ) ^ T (p.level b) * Nk ^ (nw (p.level b) + δ₀ * L) := by
    rw [Submission.Lib.K4XInterface.sum_abs_inv_fin2, div_eq_mul_inv]
    calc (∑ e : Fin 2, ∑ e' : Fin 2, |p.frame b e e'|) * |(p.frame b).det|⁻¹
        ≤ (κ / (2 : ℝ) ^ T (p.level b)) * ((2 : ℝ) ^ T (p.level b) * (2 : ℝ) ^ T (p.level b) *
            Nk ^ (nw (p.level b) + δ₀ * L)) :=
          mul_le_mul hQb hinvdet (by positivity) (by positivity)
      _ = κ * (2 : ℝ) ^ T (p.level b) * Nk ^ (nw (p.level b) + δ₀ * L) := by
          field_simp
  -- boxes
  have hbox : ∀ d, pn.lev d = pn.lev b + n ∧ pn.par^[n] d = b →
      ∀ e x, x ∈ Ent d e → ∀ i, |Z x i - cen d e i| ≤
        Kb * ((2 : ℝ) ^ pn.T (pn.lev b) / (2 : ℝ) ^ pn.T (pn.lev b + n)) := by
    intro d hd e x hx i
    have hd' : p.level d = p.level b + n ∧ p.parent^[n] d = b := hd
    have hne : (Ent d e).Nonempty := ⟨x, hx⟩
    have hcen_eq : cen d e = Z hne.some := by simp only [hcen, dif_pos hne]
    rw [hcen_eq]
    have hx₀ : hne.some ∈ Ent d e := hne.some_mem
    set x₀ := hne.some with hx₀def
    obtain ⟨-, hAd, -⟩ := hdesc d hd'
    obtain ⟨-, -, hdetd, -, -, hQd, -, -, -, -, -, hAdl, hFdi, -⟩ := hp.2.2.2.2.2.2.2 d
    obtain ⟨-, hxl, hxt, -⟩ := hFdi x hx.2.1
    obtain ⟨-, hx₀l, hx₀t, -⟩ := hFdi x₀ hx₀.2.1
    have hTd : (0 : ℝ) < (2 : ℝ) ^ T (p.level d) := by positivity
    have htime : |x.2 - x₀.2| ≤ ((2 : ℝ) ^ T (p.level d))⁻¹ := by
      rw [abs_le]
      have e1 : ((p.block d : ℝ) + 1) / (2 : ℝ) ^ T (p.level d) -
          (p.block d : ℝ) / (2 : ℝ) ^ T (p.level d) = ((2 : ℝ) ^ T (p.level d))⁻¹ := by
        field_simp; ring
      constructor <;> linarith [hxt.1, hxt.2, hx₀t.1, hx₀t.2]
    have hTdd : T (p.level d) = T (p.level b + n) := by rw [hd'.1]
    have hfac : Kb * ((2 : ℝ) ^ pn.T (pn.lev b) / (2 : ℝ) ^ pn.T (pn.lev b + n)) =
        (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) * ((2 : ℝ) ^ T (p.level d))⁻¹ := by
      show Kb * ((2 : ℝ) ^ T (p.level b) / (2 : ℝ) ^ T (p.level b + n)) = _
      rw [hKb, ← hTdd]
      field_simp
    rw [hfac]
    have hbig : 1 ≤ 2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ := by
      have : 0 ≤ 2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) := by positivity
      linarith
    -- the frame distance
    have hframe := descendant_frame_close (Q_b := p.frame b) (c_b := p.center b)
      (u_b := p.slope b) (c_d := p.center d) (u_d := p.slope d) (κ := κ) (T_b := T (p.level b))
      (t := x.2) (t_d := x₀.2) (l := x.1) (l₀ := x₀.1) hdetd
      ((hAdl x.1 hxl).2.2 x.2 hxt).1 ((hAdl x₀.1 hx₀l).2.2 x.2 hxt).1
      (gchart_velocity hcb (hAd hx₀l))
    have hframe' : ‖zc (p.frame b) (p.center b) (p.slope b) x.1 x.2 -
        zc (p.frame b) (p.center b) (p.slope b) x₀.1 x₀.2‖ ≤
        (2 : ℝ) ^ T (p.level b) * ((2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) *
          ((2 : ℝ) ^ T (p.level d))⁻¹) := by
      refine hframe.trans ?_
      have hQd' : (∑ e : Fin 2, ∑ e' : Fin 2, |p.frame d e e'|) ≤
          κ * ((2 : ℝ) ^ T (p.level d))⁻¹ := by rw [← div_eq_mul_inv]; exact hQd
      have hs0 : 0 ≤ ∑ e : Fin 2, ∑ e' : Fin 2, |p.frame d e e'| := by positivity
      have h1 : (∑ e : Fin 2, ∑ e' : Fin 2, |(p.frame b)⁻¹ e e'|) *
          (∑ e : Fin 2, ∑ e' : Fin 2, |p.frame d e e'|) * (2 * κ) ≤
          (κ * (2 : ℝ) ^ T (p.level b) * Nk ^ (nw (p.level b) + δ₀ * L)) *
            (κ * ((2 : ℝ) ^ T (p.level d))⁻¹) * (2 * κ) := by
        gcongr
      have h2 : |x.2 - x₀.2| * (2 * κ * (2 : ℝ) ^ T (p.level b)) ≤
          ((2 : ℝ) ^ T (p.level d))⁻¹ * (2 * κ * (2 : ℝ) ^ T (p.level b)) :=
        mul_le_mul_of_nonneg_right htime (by positivity)
      calc _ ≤ (κ * (2 : ℝ) ^ T (p.level b) * Nk ^ (nw (p.level b) + δ₀ * L)) *
            (κ * ((2 : ℝ) ^ T (p.level d))⁻¹) * (2 * κ) +
            ((2 : ℝ) ^ T (p.level d))⁻¹ * (2 * κ * (2 : ℝ) ^ T (p.level b)) := add_le_add h1 h2
        _ = _ := by ring
    simp only [hZ]
    rw [affineBase_frame, affineBase_frame]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc |x.2 - x₀.2| ≤ ((2 : ℝ) ^ T (p.level d))⁻¹ := htime
        _ = 1 * ((2 : ℝ) ^ T (p.level d))⁻¹ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hbig (by positivity)
    · have hc := (abs_apply_le_norm _ 0).trans hframe'
      simp only [PiLp.sub_apply] at hc
      have : |((2 : ℝ) ^ T (p.level b))⁻¹ * zc (p.frame b) (p.center b) (p.slope b) x.1 x.2 0 -
          ((2 : ℝ) ^ T (p.level b))⁻¹ * zc (p.frame b) (p.center b) (p.slope b) x₀.1 x₀.2 0| ≤
          (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) * ((2 : ℝ) ^ T (p.level d))⁻¹ := by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hTb), inv_mul_le_iff₀ hTb]
        exact hc
      simpa using this
    · have hc := (abs_apply_le_norm _ 1).trans hframe'
      simp only [PiLp.sub_apply] at hc
      have : |((2 : ℝ) ^ T (p.level b))⁻¹ * zc (p.frame b) (p.center b) (p.slope b) x.1 x.2 1 -
          ((2 : ℝ) ^ T (p.level b))⁻¹ * zc (p.frame b) (p.center b) (p.slope b) x₀.1 x₀.2 1| ≤
          (2 * κ ^ 3 * Nk ^ (nw (p.level b) + δ₀ * L) + 2 * κ) * ((2 : ℝ) ^ T (p.level d))⁻¹ := by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hTb), inv_mul_le_iff₀ hTb]
        exact hc
      simpa using this
  -- oscillation of the old test within an entry and a base cell
  have hub : ‖p.slope b‖ ≤ Nk ^ Mp := by
    have := norm_nonneg (p.center b)
    linarith
  have hosc : ∀ d, pn.lev d = pn.lev b + n ∧ pn.par^[n] d = b →
      ∀ e x, x ∈ Ent d e → ∀ y, y ∈ Ent d e →
        baseCode bm (Z x) = baseCode bm (Z y) → |sig x - sig y| ≤ Rr * bm := by
    intro d hd e x hx y hy hcode
    have hd' : p.level d = p.level b + n ∧ p.parent^[n] d = b := hd
    obtain ⟨hwd, -, -⟩ := hdesc d hd'
    obtain ⟨-, hjd, -, -, -, -, hRd, hRdc, -, -, -, hAdl, hFdi, -⟩ := hp.2.2.2.2.2.2.2 d
    obtain ⟨-, hxl, hxt, hxD⟩ := hFdi x hx.2.1
    obtain ⟨-, hyl, hyt, hyD⟩ := hFdi y hy.2.1
    have hxA := hAdl x.1 hxl
    have hyA := hAdl y.1 hyl
    have hxR := (hxA.2.2 x.2 hxt).2.1
    have hyR := (hyA.2.2 y.2 hyt).2.1
    rw [hd'.1] at hxR hyR
    rw [hwd] at hxD hyD
    obtain ⟨-, hylo, hyto, -⟩ := hFo y (hSo hy.1)
    have hyAo := hAo y.1 hylo
    have hOD := (hyAo.2.2 y.2 hyto).2.2.1
    have hOC := (hyAo.2.2 y.2 hyto).2.2.2
    rw [hwo] at hOD hOC
    have hBk : 0 < B (p.world b) / κ := by positivity
    have hDx : eval (point x.1 x.2) (pderiv 3 (p.quad d)) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hxD; linarith
    have hDy : eval (point y.1 y.2) (pderiv 3 (p.quad d)) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hyD; linarith
    have hsame : 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d)) *
        eval (point y.1 y.2) (pderiv 3 (p.quad d)) := by
      have hx3 := hx.2.2
      have hy3 := hy.2.2
      rcases lt_or_gt_of_ne hDx with hneg | hpos
      · have hne0 : ¬ (e = 0) := fun he => absurd (hx3.mp he) (not_lt.mpr hneg.le)
        have hyneg : ¬ 0 < eval (point y.1 y.2) (pderiv 3 (p.quad d)) :=
          fun h => hne0 (hy3.mpr h)
        have : eval (point y.1 y.2) (pderiv 3 (p.quad d)) < 0 :=
          lt_of_le_of_ne (not_lt.mp hyneg) hDy
        exact mul_pos_of_neg_of_neg hneg this
      · exact mul_pos hpos (hy3.mp (hx3.mpr hpos))
    have hxu := block_unit hjd hxt
    have hyu := block_unit hjd hyt
    have hyb := graphPoint_bound hNM hyA.2.1 hyu.1 hyu.2
    have hxb := graphPoint_bound hNM hxA.2.1 hxu.1 hxu.2
    have hclose := physical_close_of_code hdetb hQb hub hbm hcode
    have hs2 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤ κ * md := by
      have : md ≤ κ * md := le_mul_of_one_le_left hmdpos.le hκ
      linarith
    have hosc0 := Analytic.entry_oscillation hRd hRo hκ hB hmdpos hmdo hxR hyR hxD hyD hsame
      (by positivity) hRdc (by positivity) hRoc (by positivity) hyb (hxb 3) (by positivity) hδ1
      hclose hsmall1 hs2 hsmall2 hOD hOC
    simp only [hsig]
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos hbm hwidth)]
    calc bm / width * |eval (point x.1 x.2) (p.quad o) - eval (point y.1 y.2) (p.quad o)|
        ≤ bm / width * ((1 + 6 * κ ^ 3 + 18 * κ ^ 5) * md) :=
          mul_le_mul_of_nonneg_left hosc0 (by positivity)
      _ = Rr * bm := by rw [hRr]; field_simp
  obtain ⟨Sj, hcard, hcov⟩ := Broad.PhysicalGraphCells.actual_packet_graph_cover hpv hNpos b n 2
    Z sig Ent cen hKb0 hRr0 hbm hresolve hbox hosc
  refine ⟨Sj, ?_, ?_⟩
  · have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at hcard
    exact hcard
  · intro x hx
    obtain ⟨b', hb'l, hb'w, hxb'⟩ := hSterm x hx
    have hk : m - 1 - (p.level b + n) ≤ p.level b' := by omega
    obtain ⟨hdl, hdw, -, hdF⟩ := PathPackets.iterate_parent hp (m - 1 - (p.level b + n)) b' hk
    set d := p.parent^[m - 1 - (p.level b + n)] b' with hd
    have hdlev : p.level d = p.level b + n := by omega
    obtain ⟨hal, haw, -, haF⟩ := PathPackets.iterate_parent hp n d (by omega)
    have hanc : p.parent^[n] d = b :=
      PathPackets.eq_of_inner_time hp (by omega) (haw.trans (hdw.trans hb'w)) (haF (hdF hxb'))
        (hSb hx) (hSopen x hx)
    set e : Fin 2 := if 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d)) then 0 else 1 with he
    have hxe : x ∈ Ent d e := by
      refine ⟨hx, hdF hxb', ?_⟩
      by_cases hpos : 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d))
      · simp [he, hpos]
      · simp [he, hpos]
    have := hcov d ⟨hdlev, hanc⟩ e x hxe
    rw [jointCode_eq_pointCode hbm hwidth]
    exact this


/-- **Old-test closeness inside one entry** of a support-level descendant `d` of `b`: two
incidences of `d` (the second also of the old packet `o`) with the same sign of `∂₃ R_d` and the
same affine base cell have old tests within `(1 + 6κ³ + 18κ⁵) mesh(r_d)`. -/
theorem PathPackets.entry_close
    (hp : p.Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ) (hN : 1 ≤ Nk)
    (b o : Fin p.count) (hwo : p.world o = p.world b) (hB : 0 < B (p.world b))
    (n : ℕ) (d : Fin p.count) (hd : p.level d = p.level b + n ∧ p.parent^[n] d = b)
    {bm : ℝ} (hbm : 0 < bm)
    (hmdo : mesh Nk (r (p.level b + n)) ≤ mesh Nk (r (p.level o)))
    (hδ1 : bm * (Nk ^ Mp + 2 * κ + 1) ≤ 1)
    (hsmall1 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤
      B (p.world b) / (2 * κ))
    (hsmall2 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤
      mesh Nk (r (p.level b + n)))
    {x y : Event} (hxd : x ∈ p.incidence d) (hyd : y ∈ p.incidence d)
    (hyo : y ∈ p.incidence o)
    (hsign : 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d)) ↔
      0 < eval (point y.1 y.2) (pderiv 3 (p.quad d)))
    (hcode : baseCode bm (affineBase (frameIntercept (T (p.level b)) (p.center b) (p.slope b)
        (p.frame b)) (frameVelocity (T (p.level b)) (p.slope b) (p.frame b)) x) =
      baseCode bm (affineBase (frameIntercept (T (p.level b)) (p.center b) (p.slope b)
        (p.frame b)) (frameVelocity (T (p.level b)) (p.slope b) (p.frame b)) y)) :
    |eval (point x.1 x.2) (p.quad o) - eval (point y.1 y.2) (p.quad o)| ≤
      (1 + 6 * κ ^ 3 + 18 * κ ^ 5) * mesh Nk (r (p.level b + n)) := by
  have hκ : 1 ≤ κ := hp.1
  have hκ0 : 0 < κ := by linarith
  have hNM : 1 ≤ Nk ^ Mp := one_le_pow₀ hN
  have hmdpos : 0 < mesh Nk (r (p.level b + n)) := by unfold mesh; positivity
  have hwd : p.world d = p.world b := by
    have h := PathPackets.iterate_parent hp n d (by omega)
    rw [hd.2] at h
    exact h.2.1.symm
  obtain ⟨-, -, hdetb, hcub, -, hQb, -, -, -, -, -, -, -, -, -, -, -⟩ := hp.2.2.2.2.2.2.2 b
  obtain ⟨-, -, -, -, -, -, hRo, hRoc, -, -, -, hAo, hFo, -⟩ := hp.2.2.2.2.2.2.2 o
  obtain ⟨-, hjd, -, -, -, -, hRd, hRdc, -, -, -, hAdl, hFdi, -⟩ := hp.2.2.2.2.2.2.2 d
  have hub : ‖p.slope b‖ ≤ Nk ^ Mp := by
    have := norm_nonneg (p.center b)
    linarith
  obtain ⟨-, hxl, hxt, hxD⟩ := hFdi x hxd
  obtain ⟨-, hyl, hyt, hyD⟩ := hFdi y hyd
  have hxA := hAdl x.1 hxl
  have hyA := hAdl y.1 hyl
  have hxR := (hxA.2.2 x.2 hxt).2.1
  have hyR := (hyA.2.2 y.2 hyt).2.1
  rw [hd.1] at hxR hyR
  rw [hwd] at hxD hyD
  obtain ⟨-, hylo, hyto, -⟩ := hFo y hyo
  have hyAo := hAo y.1 hylo
  have hOD := (hyAo.2.2 y.2 hyto).2.2.1
  have hOC := (hyAo.2.2 y.2 hyto).2.2.2
  rw [hwo] at hOD hOC
  have hBk : 0 < B (p.world b) / κ := by positivity
  have hDx : eval (point x.1 x.2) (pderiv 3 (p.quad d)) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hxD; linarith
  have hDy : eval (point y.1 y.2) (pderiv 3 (p.quad d)) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hyD; linarith
  have hsame : 0 < eval (point x.1 x.2) (pderiv 3 (p.quad d)) *
      eval (point y.1 y.2) (pderiv 3 (p.quad d)) := by
    rcases lt_or_gt_of_ne hDx with hneg | hpos
    · have hyneg : ¬ 0 < eval (point y.1 y.2) (pderiv 3 (p.quad d)) :=
        fun h => absurd (hsign.mpr h) (not_lt.mpr hneg.le)
      have : eval (point y.1 y.2) (pderiv 3 (p.quad d)) < 0 :=
        lt_of_le_of_ne (not_lt.mp hyneg) hDy
      exact mul_pos_of_neg_of_neg hneg this
    · exact mul_pos hpos (hsign.mp hpos)
  have hxu := block_unit hjd hxt
  have hyu := block_unit hjd hyt
  have hyb := graphPoint_bound hNM hyA.2.1 hyu.1 hyu.2
  have hxb := graphPoint_bound hNM hxA.2.1 hxu.1 hxu.2
  have hclose := physical_close_of_code hdetb hQb hub hbm hcode
  have hs2 : 162 * Nk ^ Mp * (1 + 2 * Nk ^ Mp) ^ 2 * (bm * (Nk ^ Mp + 2 * κ + 1)) ≤
      κ * mesh Nk (r (p.level b + n)) := by
    have : mesh Nk (r (p.level b + n)) ≤ κ * mesh Nk (r (p.level b + n)) :=
      le_mul_of_one_le_left hmdpos.le hκ
    linarith
  exact Analytic.entry_oscillation hRd hRo hκ hB hmdpos hmdo hxR hyR hxD hyD hsame
    (by positivity) hRdc (by positivity) hRoc (by positivity) hyb (hxb 3) (by positivity) hδ1
    hclose hsmall1 hs2 hsmall2 hOD hOC

end

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
