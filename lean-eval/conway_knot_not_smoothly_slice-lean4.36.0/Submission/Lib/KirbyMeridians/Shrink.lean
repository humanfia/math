import Submission.Lib.KirbyMeridians.Meridian
namespace Submission.Lib.KirbyMeridians

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open scoped ContDiff Topology unitInterval NNReal

noncomputable section

/-- The uniform small-displacement isotopy supplied by the inscribed-polygon theorem. -/
def ExtendsSmallDisplacements : Prop :=
  ∀ v : R3 → R3, LipschitzWith (1/2 : ℝ≥0) v → ∃ Φ : TopAmbientIsotopy,
    ∀ t : unitInterval, ∀ x : R3, Φ.H t x = x + (t : ℝ) • v x

private def repeatIsotopy (Φ : TopAmbientIsotopy) : ℕ → TopAmbientIsotopy
  | 0 => Submission.Lib.PolygonRounding.identityIsotopy
  | n+1 => compIsotopy Φ (repeatIsotopy Φ n)

private theorem repeatIsotopy_apply (Φ : TopAmbientIsotopy) (n : ℕ) (t : ℝ) (x : R3) :
    (repeatIsotopy Φ n).H t x = (Φ.H t)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Φ.H t ((repeatIsotopy Φ n).H t x) = _
    rw [ih,iterate_succ_apply']

/-- Shrink a compact convex set toward a point by an ambient isotopy.
A smooth map equal to the center on the set prescribes which additional points
must stay fixed: its fixed points remain fixed throughout the construction. -/
private theorem relative_dilation (ext : ExtendsSmallDisplacements) {K C : Set R3} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hC : IsClosed C) (hdis : Disjoint K C) {c : R3} (hc : c ∈ K)
    (P : R3 → R3) (hs : ContDiff ℝ ∞ P) (hP : EqOn P (fun _ => c) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (Φ : TopAmbientIsotopy), 0 < r ∧ r < ε ∧
      EqOn (Φ.H 1) (AffineMap.homothety c r) K ∧
      ∀ t : unitInterval, ∀ x : R3, x ∈ C ∨ P x = x → Φ.H t x = x := by
  obtain ⟨L,hL,hi,hsu⟩ := exists_compact_between hK hC.isOpen_compl hdis.subset_compl_right
  obtain ⟨β,hβ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed hi
  have cβ : HasCompactSupport β := hL.of_isClosed_subset isClosed_closure
    (closure_minimal (hsupp ▸ interior_subset) hL.isClosed)
  let w (x : R3) := β x • (P x - x)
  have hw : ContDiff ℝ ∞ w := hβ.smul (hs.sub contDiff_id)
  obtain ⟨k,hk⟩ := hw.lipschitzWith_of_hasCompactSupport (cβ.smul_right (f' := fun x => P x - x)) (by simp)
  let δ : ℝ≥0 := (2 * (k + 1))⁻¹
  have hδ : 0 < (δ : ℝ) := by dsimp [δ]; positivity
  have hδ1 : (δ : ℝ) < 1 := by
    change (2 * ((k : ℝ)+1))⁻¹ < 1
    apply (inv_lt_one₀ (by positivity)).mpr
    linarith [k.coe_nonneg]
  have hδk : δ*k ≤ (1/2 : ℝ≥0) := by
    rw [show δ = (2*(k+1))⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
    calc
      k ≤ k+1 := by simp
      _ = 2*(k+1)*(1/2) := by ring
  let v (x : R3) := (δ : ℝ) • w x
  have hv : LipschitzWith (1/2 : ℝ≥0) v := by
    apply LipschitzWith.weaken _ hδk
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((δ : ℝ) • w x) ((δ : ℝ) • w y) ≤ _
    rw [dist_smul₀,Real.norm_of_nonneg hδ.le,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk.dist_le_mul x y) hδ.le
  obtain ⟨Ψ,hΨ⟩ := ext v hv
  let r := 1-(δ : ℝ)
  have hr : 0 < r := sub_pos.mpr hδ1
  have hr1 : r < 1 := sub_lt_self _ hδ
  have hmove {x : R3} (hx : x ∈ K) : Ψ.H 1 x = AffineMap.homothety c r x := by
    rw [show Ψ.H 1 x = x + (1 : ℝ) • v x from hΨ 1 x]
    simp only [v,w,(hone _).mp hx,one_smul,show P x = c from hP hx,
      AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,r,sub_smul,one_smul,smul_sub]
    abel
  have hfix {x : R3} (hx : x ∈ C ∨ P x = x) : v x = 0 := by
    rcases hx with h | h
    · have hβ0 : β x = 0 := notMem_support.mp (hsupp ▸ fun hin => hsu (interior_subset hin) h)
      simp [v,w,hβ0]
    · simp [v,w,h]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨r^n,repeatIsotopy Ψ n,pow_pos hr _,hn,?_,?_⟩
  · intro x hx
    rw [repeatIsotopy_apply]
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,hmove (x := AffineMap.homothety c (r^n) x) (by
        rw [AffineMap.homothety_eq_lineMap]
        exact hcv.mapsTo_lineMap hc hx ⟨(pow_pos hr n).le,pow_le_one₀ hr.le hr1.le⟩),
        ← AffineMap.homothety_mul_apply,pow_succ']
  · intro t x hx
    rw [repeatIsotopy_apply]
    exact (show IsFixedPt (Ψ.H t) x by simp [IsFixedPt,hΨ,hfix hx]).iterate n

/-- Shrink the red triangle arbitrarily close to its unique piercing. The entire
crossing edge and both complementary polygonal components are fixed throughout. -/
theorem MeridianDisk.shrink_of_displacement (ext : ExtendsSmallDisplacements) {dot killed survivor : Loop} (m : MeridianDisk dot killed survivor)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (Φ : TopAmbientIsotopy), 0 < r ∧ r < ε ∧
      EqOn (Φ.H 1) (AffineMap.homothety m.center r) (convexHull ℝ ({m.a,m.b,m.c} : Set R3)) ∧
      ∀ t : unitInterval, EqOn (Φ.H t) id (loopImage killed ∪ loopImage survivor) := by
  let D := convexHull ℝ ({m.a,m.b,m.c} : Set R3)
  have hcen : m.center ∈ D := ((m.disk_inter_killed ▸ mem_singleton m.center) :
    m.center ∈ convexHull ℝ _ ∩ loopImage killed).1
  have hD : IsCompact D := (toFinite _).isCompact_convexHull ℝ
  let C := m.rest ∪ loopImage survivor
  have hC : IsClosed C := m.closed_rest.union (by
    rw [Submission.Lib.KirbyIsotopy.loopImage_closure]; exact isClosed_closure)
  let d := m.height m.v - m.height m.u
  have hd : d ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have hp := m.transverse
    rw [eq] at hp
    nlinarith [sq_nonneg (m.height m.u)]
  let P (x : R3) := AffineMap.lineMap m.u m.v ((m.height x-m.height m.u)/d)
  have hH : ContDiff ℝ ∞ m.height :=
    (ContinuousAffineMap.mk m.height m.height.continuous_of_finiteDimensional).contDiff
  have sm : ContDiff ℝ ∞ P := (AffineMap.contDiff_lineMap m.u m.v).comp
    ((hH.sub contDiff_const).div_const d)
  have axis {x : R3} (hx : x ∈ segment ℝ m.u m.v) : P x = x := by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    apply congrArg (AffineMap.lineMap m.u m.v)
    rw [m.height.apply_lineMap,AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    apply (div_eq_iff hd).mpr
    dsimp [d]
    ring
  have hcaxis := axis (openSegment_subset_segment _ _ _ m.center_in_edge)
  have constP : EqOn P (fun _ => m.center) D := by
    intro x hx
    change P x = m.center
    rw [← hcaxis]
    apply congrArg (AffineMap.lineMap m.u m.v)
    rw [m.height_zero _ hx,m.height_zero _ hcen]
  obtain ⟨r,Φ,hr,he,hmove,hfix⟩ := relative_dilation ext hD (convex_convexHull ..) hC
    m.clearance hcen P sm constP hε
  refine ⟨r,Φ,hr,he,hmove,?_⟩
  intro t x hx
  rcases hx with h | h
  · rw [m.killed_eq] at h
    exact h.elim (fun hs => hfix _ _ (.inr (axis hs))) (fun hs => hfix _ _ (.inl (.inl hs)))
  · exact hfix _ _ (.inl (.inr h))

end
end Submission.Lib.KirbyMeridians
