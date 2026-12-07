import Submission.Lib.KnotTrace

-- Adapted from: here:root
-- x0001, proof of thickening in Submission/Obl/Root at ac5288a.

namespace Submission.Lib.SliceHandle

open LeanEval.KnotTheory Set Filter Function
open scoped Topology

theorem disk2_compact : IsCompact disk2 := by
  have hclosed : IsClosed disk2 :=
    isClosed_le (f := fun p : ℝ × ℝ => p.1^2+p.2^2) (g := fun _ => 1)
      (by fun_prop) continuous_const
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    (t := disk2) (s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  rintro ⟨x,y⟩ hp
  change x^2+y^2 ≤ 1 at hp
  change (-1 ≤ x ∧ x ≤ 1) ∧ -1 ≤ y ∧ y ≤ 1
  constructor <;> constructor <;>
    nlinarith only [hp, sq_nonneg x, sq_nonneg y, sq_nonneg (x+1), sq_nonneg (x-1),
      sq_nonneg (y+1), sq_nonneg (y-1)]

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projecting back onto the tangent space reduces a full-rank map to the inverse function theorem. -/
private theorem injOn_nhds_of_immersion [CompleteSpace E] [FiniteDimensional ℝ F]
    {f : E → F} {p : E} (hs : ContDiffAt ℝ 1 f p) (hi : Injective (fderiv ℝ f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hs' : ContDiffAt ℝ 1 (L ∘ f) p := L.contDiff.contDiffAt.comp p hs
  have hd : HasFDerivAt (L ∘ f) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p :=
    (L.hasFDerivAt.comp p (hs.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext hL)
  let homeo := hs'.toOpenPartialHomeomorph _ hd one_ne_zero
  exact ⟨homeo.source, homeo.open_source.mem_nhds (hs'.mem_toOpenPartialHomeomorph_source hd
    one_ne_zero), (show InjOn (L ∘ f) homeo.source from homeo.injOn).of_comp⟩

end


open ContinuousLinearMap Function Set Filter
open scoped Topology

universe u

private theorem euclidean_left_inverses (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    [CompleteSpace E] [CompleteSpace F] :
    ∃ L : (E →L[ℝ] F) → (F →L[ℝ] E), ∀ A : E →L[ℝ] F, Injective A →
      ContDiffAt ℝ (⊤ : ℕ∞) L A ∧ LeftInverse (L A) A := by
  let G (A : E →L[ℝ] F) := adjoint A ∘L A
  refine ⟨fun A => (G A).inverse ∘L adjoint A, ?_⟩
  intro A hA
  have hinj : Injective (G A) := A.adjoint_comp_self_injective_iff.mpr hA
  have hbi : (G A).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (G A) (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := (G A).toLinearMap) hinj)),
      rfl⟩
  let adjCL : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    { toFun := adjoint, map_add' := map_add _, map_smul' := by intro r t; simp,
      cont := adjoint.continuous }
  have hadj : ContDiff ℝ (⊤ : ℕ∞) (adjoint (𝕜 := ℝ) (E := E) (F := F)) :=
    adjCL.contDiff
  exact ⟨(hbi.contDiffAt_map_inverse.comp A (hadj.clm_comp contDiff_id).contDiffAt).clm_comp
    hadj.contDiffAt, hbi.inverse_apply_self⟩

private theorem exists_smooth_left_inverses (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ L : (E →L[ℝ] F) → (F →L[ℝ] E), ∀ A : E →L[ℝ] F, Injective A →
      ContDiffAt ℝ (⊤ : ℕ∞) L A ∧ LeftInverse (L A) A := by
  let e := _root_.toEuclidean (E := E)
  let f := _root_.toEuclidean (E := F)
  obtain ⟨L, hL⟩ := euclidean_left_inverses
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
  refine ⟨fun A => (f.symm.arrowCongr e.symm) (L ((e.arrowCongr f) A)), ?_⟩
  intro A hi
  obtain ⟨hs, hl⟩ := hL ((e.arrowCongr f) A) (f.injective.comp (hi.comp e.symm.injective))
  refine ⟨(f.symm.arrowCongr e.symm).contDiff.contDiffAt.comp A
    (hs.comp A (e.arrowCongr f).contDiff.contDiffAt), ?_⟩
  intro x
  have h := hl (e x)
  simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  simp [ContinuousLinearEquiv.arrowCongr_apply, h]


/-- Trivialize a family of tangent frames over a compact star-shaped parameter set.
Between consecutive points on a radius, a linear update carries one frame to the next.
Compactness supplies one subdivision for which all the updates are injective. -/
theorem transport_frames {P : Type u} {E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Set P} (hc : IsCompact K) (hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, t • p ∈ K)
    (A : P → E →L[ℝ] F) (hs : ContDiff ℝ (⊤ : ℕ∞) A) (hi : ∀ p ∈ K, Injective (A p)) :
    ∃ B : P → F →L[ℝ] F, ∀ p ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) B p ∧ Injective (B p) ∧
      ∀ e : E, B p (A 0 e) = A p e := by
  obtain ⟨L, hL⟩ := exists_smooth_left_inverses E F
  let update (p q : P) := ContinuousLinearMap.id ℝ F + (A q - A p) ∘L L (A p)
  have acts {p q : P} (hp : p ∈ K) (e : E) : update p q (A p e) = A q e := by
    change A p e + (A q ((L (A p)) (A p e)) - A p ((L (A p)) (A p e))) = A q e
    rw [(hL _ (hi p hp)).2 e]
    abel
  have smoothUpdate {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {u v : X → P}
      (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x) (hv : ContDiffAt ℝ (⊤ : ℕ∞) v x) (hx : u x ∈ K) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => update (u z) (v z)) x := by
    have h₁ := hs.contDiffAt.comp x hu
    have h₂ := hs.contDiffAt.comp x hv
    exact contDiffAt_const.add ((h₂.sub h₁).clm_comp ((hL _ (hi _ hx)).1.comp x h₁))
  let inc (v : ℝ × (ℝ × P)) := update (v.2.1 • v.2.2) ((v.2.1+v.1) • v.2.2)
  have good : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ tp ∈ Icc (0 : ℝ) 1 ×ˢ K, Injective (inc (δ,tp)) := by
    apply (isCompact_Icc.prod hc).eventually_forall_of_forall_eventually
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    have hinc : ContDiffAt ℝ (⊤ : ℕ∞) inc (0,(t,p)) := smoothUpdate
      (u := fun v : ℝ × (ℝ × P) => v.2.1 • v.2.2)
      (v := fun v : ℝ × (ℝ × P) => (v.2.1 + v.1) • v.2.2) (x := (0,t,p))
      (by fun_prop) (by fun_prop) (hstar t ht p hp)
    apply hinc.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    simpa [inc, update] using (injective_id : Injective (@id F))
  obtain ⟨n, hstep⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually good).exists
  let time (i : ℕ) := (i : ℝ) / (n + 1 : ℝ)
  have time_mem {i} (h : i ≤ n+1) : time i ∈ Icc (0 : ℝ) 1 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr (by exact_mod_cast h)⟩
  have step (i : ℕ) {p : P} (h : i ≤ n+1) (hp : p ∈ K) :
      Injective (update (time i • p) (time (i+1) • p)) := by
    have he := hstep (time i,p) ⟨time_mem h,hp⟩
    have ht : time (i+1) = time i + 1 / (n+1 : ℝ) := by simp [time, add_div]
    simpa only [inc, ht] using he
  let B : ℕ → P → F →L[ℝ] F := Nat.rec (fun _ => ContinuousLinearMap.id ℝ F)
    (fun i prev p => update (time i • p) (time (i+1) • p) ∘L prev p)
  have aux (i : ℕ) (h : i ≤ n+1) (p : P) (hp : p ∈ K) :
      ContDiffAt ℝ (⊤ : ℕ∞) (B i) p ∧ Injective (B i p) ∧
      ∀ e : E, B i p (A 0 e) = A (time i • p) e := by
    induction i with
    | zero =>
      exact ⟨contDiffAt_const, injective_id, fun e => by simp [B,time]⟩
    | succ i ih =>
      have hle := Nat.le_of_succ_le h
      obtain ⟨hsm, hinj, hact⟩ := ih hle
      have hk := hstar _ (time_mem hle) p hp
      refine ⟨(smoothUpdate (u := fun x : P => time i • x) (v := fun x : P => time (i+1) • x) (x := p)
        (by fun_prop) (by fun_prop) hk).clm_comp hsm, (step i hle hp).comp hinj, ?_⟩
      intro e
      change update _ _ (B i p (A 0 e)) = _
      rw [hact, acts hk]
  refine ⟨B (n+1), fun p hp => ?_⟩
  simpa [time, (show (n : ℝ)+1 ≠ 0 by positivity)] using aux (n+1) le_rfl p hp

theorem complementary_frame {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + Module.finrank ℝ G)
    (A : E →L[ℝ] F) (hA : Injective A) :
    ∃ N : G →L[ℝ] F, Injective (A.coprod N) := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hA
  have hrank := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL.surjective, finrank_top] at hrank
  let e : G ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq (by omega)
  let N : G →L[ℝ] F := L.ker.subtypeL ∘L (e : G →L[ℝ] L.ker)
  refine ⟨N, ?_⟩
  rintro ⟨x,v⟩ ⟨y,w⟩ he
  change A x + N v = A y + N w at he
  have hz (u : G) : L (N u) = 0 := (e u).property
  have hxy := congrArg L he
  simp only [map_add, hL _, hz, add_zero] at hxy
  subst y
  exact Prod.ext rfl (e.injective (Subtype.ext (add_left_cancel he)))



open LeanEval.KnotTheory Set ContinuousLinearMap Function
open Submission.Lib.KnotTrace (Plane FourSpace)

private theorem uncorrected_disk_frame {J : Knot} (D : Lib.KnotTrace.TransverseSliceDisk J) :
    ∃ N : Plane → Plane →L[ℝ] FourSpace, ∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p ∧
      Injective ((fderiv ℝ D.disk p).coprod (N p)) := by
  let A := fderiv ℝ D.disk
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := D.smooth.fderiv_right (by decide)
  have star (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : Plane) (hp : p ∈ disk2) : t • p ∈ disk2 := by
    change (t * p.1)^2 + (t * p.2)^2 ≤ 1
    rw [mul_pow, mul_pow, ← mul_add]
    calc
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ ≤ 1 := by simpa using pow_le_one₀ (n := 2) ht.1 ht.2
  obtain ⟨B, hB⟩ := transport_frames disk2_compact star A hA D.immersion
  have hzero : (0 : Plane) ∈ disk2 := by norm_num [disk2]
  obtain ⟨N₀, hN₀⟩ := complementary_frame (G := Plane)
    (by norm_num [Module.finrank_prod, finrank_euclideanSpace_fin, FourSpace, Plane, R3])
    (A 0) (D.immersion 0 hzero)
  refine ⟨fun p => B p ∘L N₀, ?_⟩
  intro p hp
  obtain ⟨hs, hinj, hact⟩ := hB p hp
  refine ⟨hs.clm_comp contDiffAt_const, ?_⟩
  have iden : (A p).coprod (B p ∘L N₀) = B p ∘L ((A 0).coprod N₀) := by
    apply ContinuousLinearMap.ext
    intro z
    change A p z.1 + B p (N₀ z.2) = B p (A 0 z.1 + N₀ z.2)
    rw [map_add, hact]
  rw [show (fderiv ℝ D.disk p) = A p from rfl, iden]
  exact hinj.comp hN₀

/-- A complementary frame for the disk, with height component divisible by the
height of the disk. This makes every boundary fiber horizontal and allows the
whole fiber over an interior point to stay strictly above the floor after scaling. -/
theorem slice_disk_frame {J : Knot} (D : Lib.KnotTrace.TransverseSliceDisk J) :
    ∃ (N : Plane → Plane →L[ℝ] FourSpace) (b : Plane → Plane →L[ℝ] ℝ),
      ∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p ∧ ContDiffAt ℝ (⊤ : ℕ∞) b p ∧
        Injective ((fderiv ℝ D.disk p).coprod (N p)) ∧
        ∀ v : Plane, (N p v).2 = (D.disk p).2 * b p v := by
  obtain ⟨M, hM⟩ := uncorrected_disk_frame D
  let A := fderiv ℝ D.disk
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := D.smooth.fderiv_right (by decide)
  let H (p : Plane) := (D.disk p).2
  let R (p : Plane) := (A p p).2
  let den (p : Plane) := R p ^ 2 + H p ^ 2
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := D.smooth.snd
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := (hA.clm_apply contDiff_id).snd
  have hden : ContDiff ℝ (⊤ : ℕ∞) den := (hR.pow 2).add (hH.pow 2)
  have full (p : Plane) (hp : p ∈ disk2) : den p ≠ 0 := by
    intro he
    change R p ^ 2 + H p ^ 2 = 0 at he
    have hz : H p = 0 := by nlinarith only [he, sq_nonneg (R p), sq_nonneg (H p)]
    have hc := (D.height_zero p hp).mp hz
    have ht := D.transverse p hc
    rw [((D.smooth.differentiable (by decide) p).hasFDerivAt.snd).fderiv] at ht
    change R p < 0 at ht
    nlinarith only [he, hz, sq_pos_of_neg ht]
  let z (p : Plane) := ContinuousLinearMap.snd ℝ R3 ℝ ∘L M p
  let corr (p : Plane) := (z p).smulRight ((R p / den p) • p)
  let N (p : Plane) := M p - A p ∘L corr p
  refine ⟨N, fun p => (H p / den p) • z p, ?_⟩
  intro p hp
  obtain ⟨hsm, hinj⟩ := hM p hp
  have hzs : ContDiffAt ℝ (⊤ : ℕ∞) z p := contDiffAt_const.clm_comp hsm
  have hcs : ContDiffAt ℝ (⊤ : ℕ∞) corr p :=
    hzs.smulRight <| ((hR.contDiffAt.div hden.contDiffAt (full p hp)).smul contDiffAt_id)
  refine ⟨hsm.sub (hA.contDiffAt.clm_comp hcs),
    (hH.contDiffAt.div hden.contDiffAt (full p hp)).smul hzs, ?_, ?_⟩
  · rintro ⟨u,v⟩ ⟨u',v'⟩ he
    have heq : (A p).coprod (M p) (u - corr p v, v) =
        (A p).coprod (M p) (u' - corr p v', v') := by
      change A p u + (M p v - A p (corr p v)) = A p u' + (M p v' - A p (corr p v')) at he
      change A p (u - corr p v) + M p v = A p (u' - corr p v') + M p v'
      simpa only [map_sub, sub_add_eq_add_sub, add_sub_assoc] using he
    obtain ⟨hu,hv⟩ := Prod.mk.inj (hinj heq)
    subst v'
    exact Prod.ext (sub_left_inj.mp hu) rfl
  · intro v
    change (M p v).2 - (A p ((z p v) • ((R p / den p) • p))).2 = H p * ((H p / den p) * z p v)
    simp only [map_smul, Prod.smul_snd, smul_eq_mul]
    change z p v - z p v * (R p / den p * R p) = _
    field_simp [full p hp]
    dsimp [den]
    ring


open scoped Topology

/-- A transverse slice disk thickens to an embedded four-dimensional handle.
The fibers over its boundary lie in the floor and all other fibers are above it. -/
theorem exists_slice_handle {J : Knot} (D : Lib.KnotTrace.TransverseSliceDisk J) :
    ∃ (N : Plane → Plane →L[ℝ] FourSpace) (ε : ℝ), 0 < ε ∧
      let tube (z : Plane × Plane) := D.disk z.1 + N z.1 z.2
      let S := disk2 ×ˢ Metric.ball (0 : Plane) ε
      InjOn tube S ∧
        ∀ z ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) tube z ∧ Injective (fderiv ℝ tube z) ∧
          0 ≤ (tube z).2 ∧ ((tube z).2 = 0 ↔ z.1 ∈ circle1) := by
  obtain ⟨N, b, hframe⟩ := slice_disk_frame D
  let tube (z : Plane × Plane) := D.disk z.1 + N z.1 z.2
  have hs {p : Plane} (hp : p ∈ disk2) (v : Plane) : ContDiffAt ℝ (⊤ : ℕ∞) tube (p,v) :=
    (D.smooth.contDiffAt.comp _ contDiffAt_fst).add
      (((hframe p hp).1.comp _ contDiffAt_fst).clm_apply contDiffAt_snd)
  have hd {p : Plane} (hp : p ∈ disk2) : Injective (fderiv ℝ tube (p,0)) := by
    have hD := (D.smooth.differentiable (by decide) p).hasFDerivAt
    have hN := ((hframe p hp).1.differentiableAt (by decide)).hasFDerivAt
    have h := (hD.comp (p,(0 : Plane)) hasFDerivAt_fst).add
      ((hN.comp (p,(0 : Plane)) hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (p,(0 : Plane)))))
    have hder : fderiv ℝ tube (p,0) = (fderiv ℝ D.disk p).coprod (N p) := by
      rw [show fderiv ℝ tube (p,0) = _ from h.fderiv]
      apply ContinuousLinearMap.ext
      intro z
      simp [coprod_apply]
    rw [hder]
    exact (hframe p hp).2.2.1
  let K := disk2 ×ˢ {(0 : Plane)}
  have hzero : InjOn tube K := by
    rintro ⟨p,v⟩ ⟨hp, rfl⟩ ⟨q,w⟩ ⟨hq,rfl⟩ he
    exact Prod.ext (D.injOn hp hq (by simpa [tube] using he)) rfl
  obtain ⟨W, hW, hKW, hWi⟩ := hzero.exists_isOpen_superset (disk2_compact.prod isCompact_singleton)
    (by rintro ⟨p,v⟩ ⟨hp,rfl⟩; exact (hs hp 0).continuousAt)
    (by rintro ⟨p,v⟩ ⟨hp,rfl⟩; exact injOn_nhds_of_immersion ((hs hp 0).of_le (by decide)) (hd hp))
  let good := {z : Plane × Plane | Injective (fderiv ℝ tube z) ∧ 0 < 1 + b z.1 z.2}
  have hg : good ∈ 𝓝ˢ K := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨p,v⟩ ⟨hp,rfl⟩
    have hi : ∀ᶠ z in 𝓝 (p,(0 : Plane)), Injective (fderiv ℝ tube z) :=
      (hs hp 0).continuousAt_fderiv (by decide) (ContinuousLinearMap.isOpen_injective.mem_nhds (hd hp))
    have hc : ContinuousAt (fun z : Plane × Plane => (1 : ℝ) + b z.1 z.2) (p,0) :=
      (contDiffAt_const.add <| (((hframe p hp).2.1.comp _ contDiffAt_fst).clm_apply
        contDiffAt_snd)).continuousAt
    exact hi.and (hc (lt_mem_nhds (show 0 < 1 + b p 0 by simp)))
  obtain ⟨O, hO, hKO, hOg⟩ := mem_nhdsSet_iff_exists.mp hg
  obtain ⟨_, V, _, hV, hK, h0, hprod⟩ := generalized_tube_lemma disk2_compact isCompact_singleton
    (hW.inter hO) (subset_inter hKW hKO)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 rfl))
  have hsub : disk2 ×ˢ Metric.ball (0 : Plane) ε ⊆ W ∩ O :=
    fun _q hq => hprod ⟨hK hq.1, hball hq.2⟩
  refine ⟨N, ε, hε, hWi.mono (hsub.trans inter_subset_left), ?_⟩
  rintro ⟨p,v⟩ h
  obtain ⟨hinj,hpos⟩ := hOg (hsub h).2
  have hheight : (tube (p,v)).2 = (D.disk p).2 * (1 + b p v) := by
    change (D.disk p).2 + (N p v).2 = _
    rw [(hframe p h.1).2.2.2 v]
    ring
  refine ⟨hs h.1 v, hinj, hheight ▸ mul_nonneg (D.height_nonneg p h.1) hpos.le, ?_⟩
  rw [hheight, mul_eq_zero, or_iff_left hpos.ne']
  exact D.height_zero p h.1

end Submission.Lib.SliceHandle
