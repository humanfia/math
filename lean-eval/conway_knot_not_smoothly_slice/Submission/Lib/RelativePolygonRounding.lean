-- Adapted from: here:o051
import Submission.Lib.PolygonRounding
import Submission.Lib.MarkedHandles

/-! Relative smoothing of simple polygons with a prescribed closed obstacle. -/
namespace Submission.Lib.RelativePolygonRounding

open Set Filter Function Metric LeanEval.KnotTheory
open Submission.Lib.PolygonRounding Submission.Lib.MarkedHandles
open scoped Topology ContDiff

/-- Round a path on a compact parameter set while fixing a prescribed closed set
disjoint from its vertices. The protected set may meet the interiors of edges. -/
theorem round_relative {D : Set ℝ} (hD : IsCompact D) {K : Set R3} (hK : IsClosed K)
    (S : Finset R3) (clear : Disjoint (S : Set R3) K)
    (p : ℝ → R3) (cp : Continuous p) (corners : ∀ c ∈ S, hasCornerAt p D c)
    (outside : ∀ t ∈ D, p t ∉ S → regularAt p t) :
    ∃ A : TopAmbientIsotopy, (∀ s, EqOn (A.H s) id K) ∧
      ∀ t ∈ D, regularAt (A.H 1 ∘ p) t := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => exact ⟨identityIsotopy, fun _ _ _ => rfl, fun t ht => outside t ht (by simp)⟩
  | @insert c S hc ih =>
    obtain ⟨a,b,L,ha,hb,hmodel⟩ := corners c (Finset.mem_insert_self ..)
    let V := {t : ℝ | ∃ v, p =ᶠ[𝓝 t] fun x => corner c a b (x-v)}
    have vo : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ ⟨v,hv⟩ =>
      hv.eventuallyEq_nhds.mono fun _ h => ⟨v,h⟩
    let O := K ∪ (S : Set R3) ∪ p '' (D \ V)
    have co : IsClosed O :=
      (hK.union S.finite_toSet.isClosed).union ((hD.diff vo).image cp).isClosed
    have away : c ∉ O := by
      rintro ((h | h) | ⟨x,⟨hx,hn⟩,eq⟩)
      · exact Set.disjoint_left.mp clear (Finset.mem_insert_self ..) h
      · exact hc h
      · exact hn ⟨x, hmodel x hx eq⟩
    obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (co.isOpen_compl.mem_nhds away)
    obtain ⟨A,f,fix,rounded,cs,reg⟩ := round_corner c a b L ha hb (half_pos hr)
    have far {x : R3} (hx : x ∈ O) : r / 2 < dist x c :=
      (half_lt_self hr).trans_le (le_of_not_gt fun h => ball (mem_ball.mpr h) hx)
    have fixes (s : ℝ) : EqOn (A.H s) id O := fun _ hx => fix s _ (far hx).le
    let q := A.H 1 ∘ p
    have germ {t : ℝ} (ht : p t ∈ O) : q =ᶠ[𝓝 t] p := by
      filter_upwards [(cp.dist continuous_const).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (far ht))] with u hu
      exact fix 1 _ (le_of_lt (mem_Ioi.mp hu))
    have pre {t : ℝ} (ht : q t ∈ S) : p t = q t :=
      (LeftInverse.injective (A.inv_left 1)) (fixes 1 (Or.inl (Or.inr ht))).symm
    obtain ⟨B,hfix,hreg⟩ := ih (clear.mono_left (by simp)) q
      ((A.continuous.uncurry_left 1).comp cp) (by
        intro d hd
        obtain ⟨u,v,L,hu,hv,model⟩ := corners d (Finset.mem_insert_of_mem hd)
        refine ⟨u,v,L,hu,hv,?_⟩
        intro t ht eq
        have hp : p t = d := (pre (eq ▸ hd)).trans eq
        exact (germ (.inl (.inr (hp ▸ hd)))).trans (model t ht hp)) (by
        intro t ht hq
        by_cases hv : t ∈ V
        · obtain ⟨v,hv⟩ := hv
          apply regularAt_congr (q := fun u => f (u-v)) _ (regularAt_comp (g := fun u => u-v)
            ⟨cs.contDiffAt,reg _⟩ (by fun_prop) (by simp))
          exact hv.mono fun u he => (congrArg (A.H 1) he).trans (rounded _)
        · have ge := germ (.inr ⟨t,⟨ht,hv⟩,rfl⟩)
          apply regularAt_congr ge (outside t ht ?_)
          rw [Finset.mem_insert]
          rintro (h | h)
          · exact hv ⟨t,hmodel t ht h⟩
          · exact hq (ge.eq_of_nhds ▸ h))
    refine ⟨compIsotopy B A, fun s x hx => ?_, hreg⟩
    change B.H s (A.H s x) = x
    rw [show A.H s x = x from fixes s (Or.inl (Or.inl hx))]
    exact hfix s hx

/-- Package a smoothed period into a knot with its *specified* image. -/
private theorem knot_of_period {n : ℝ} (hn : 0 < n) (p : ℝ → R3)
    (per : Periodic p n) (hi : InjOn p (Ico 0 n))
    (reg : ∀ t ∈ Icc 0 n, regularAt p t) : ∃ J : Knot, range J.curve = p '' Ico 0 n := by
  let v := n / (2 * Real.pi)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvn : v * (2 * Real.pi) = n := div_mul_cancel₀ _ (by positivity)
  let g := fun t : ℝ => v * t
  have hg : MapsTo g (Ico 0 (2*Real.pi)) (Ico 0 n) := fun _ ht =>
    ⟨mul_nonneg hv.le ht.1, (mul_lt_mul_of_pos_left ht.2 hv).trans_eq hvn⟩
  have rg (t : ℝ) : regularAt (p ∘ g) t := by
    let k := toIcoDiv hn 0 (g t)
    have hm : g t - k • n ∈ Ico 0 n := by simpa only [toIcoMod, zero_add] using toIcoMod_mem_Ico hn 0 (g t)
    have hs := reg _ ⟨hm.1, hm.2.le⟩
    have hd : deriv (fun s : ℝ => v*s - k • n) t ≠ 0 := by simpa using hv.ne'
    apply regularAt_congr (q := p ∘ (fun s => v*s - k • n)) _ (regularAt_comp hs (by fun_prop) hd)
    exact Eventually.of_forall fun s => (per.sub_zsmul_eq k).symm
  let J : Knot := {
    curve := p ∘ g
    smooth := contDiff_iff_contDiffAt.mpr fun t => (rg t).1
    periodic := fun t => by dsimp [g]; rw [mul_add, hvn, per]
    injOn := fun _ hx _ hy eq => mul_left_cancel₀ hv.ne' (hi (hg hx) (hg hy) eq)
    immersion := fun t => (rg t).2 }
  refine ⟨J, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,toIcoMod_mem_Ico' hn (g t),per.sub_zsmul_eq _⟩
  · rintro _ ⟨s,_,rfl⟩
    exact ⟨s/v,congrArg p (show g (s/v) = s by dsimp [g]; field_simp)⟩

/-- A periodic injection on a fundamental interval has precisely the integral
period translates of any parameter as its fiber. -/
private theorem period_fiber {p : ℝ → R3} {n : ℝ} (hn : 0 < n) (per : Periodic p n)
    (inj : InjOn p (Ico 0 n)) {t k : ℝ} (hk : k ∈ Ico 0 n) (eq : p t = p k) :
    ∃ m : ℤ, t = k + m * n := by
  let m := toIcoDiv hn 0 t
  have hmod := inj (toIcoMod_mem_Ico' hn t) hk ((per.sub_zsmul_eq m).trans eq)
  change t - m • n = k at hmod
  exact ⟨m,by rw [zsmul_eq_mul] at hmod; linarith⟩

private theorem unit_speed_projection (a b : R3) (hn : ‖a‖ = ‖b‖) (hne : a+b ≠ 0) :
    ∃ L : R3 →L[ℝ] ℝ, L a = 1 ∧ L b = 1 := by
  let l := innerSL ℝ (a+b)
  have he : l a = l b := by
    change inner ℝ (a+b) a = inner ℝ (a+b) b
    simp [inner_add_left, hn, real_inner_comm b a, add_comm]
  have hpos : 0 < l (a+b) := real_inner_self_pos.mpr hne
  rw [map_add,he] at hpos
  have hne' : l b ≠ 0 := by linarith
  exact ⟨(l b)⁻¹ • l, by simp [he,hne'], by simp [hne']⟩

/-- Smooth a simple polygon by a single ambient isotopy fixing a closed obstacle.
Only the vertices must avoid the obstacle. In particular, a straight piercing
edge can be kept unchanged throughout a prescribed disk neighborhood. -/
theorem relative_representative (P : PLKnot) (simple : P.IsSimple) {K : Set R3}
    (closed : IsClosed K) (away : ∀ x ∈ P.vertices, x ∉ K) :
    ∃ (J : Knot) (A : TopAmbientIsotopy), range J.curve = A.H 1 '' P.image ∧
      ∀ t, EqOn (A.H t) id K := by
  classical
  let n := P.vertices.length
  have hn : 0 < n := by have := P.three_le; dsimp [n]; omega
  have hz : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v := Lib.PolygonMotion.vertex P
  let w := Lib.PolygonMotion.edgeVelocity P
  have vper : Periodic v (n : ℤ) := fun k => by simp [v,Lib.PolygonMotion.vertex,n]
  have wper : Periodic w (n : ℤ) := fun k => by
    change v (k+(n:ℤ)+1) - v (k+n) = v (k+1)-v k
    rw [add_right_comm, vper, vper]
  have vmem (i : ℤ) : v i ∈ P.vertices := by
    have hm : (i % (n:ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos i hz; omega
    simp [v,Lib.PolygonMotion.vertex, List.getD_eq_getElem?_getD, n, hm, List.getElem_mem]
  have wpos (i : ℤ) : 0 < ‖w i‖ := by
    obtain ⟨L,m,hm,_,hb⟩ := Lib.PolygonMotion.positive_corner P simple i
    exact norm_pos_iff.mpr fun eq => by
      change m < L (w i) at hb
      simp [eq, hm.not_gt] at hb
  obtain ⟨j,_,hle⟩ := Finset.exists_min_image Finset.univ (fun k : Fin n => ‖w k.val‖)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let δ := ‖w j.val‖
  let speed (i : ℤ) := δ / ‖w i‖
  have sper : Periodic speed (n : ℤ) := fun i => by simp only [speed,wper i]
  have hs (i : ℤ) : speed i ∈ Ioc 0 1 := by
    refine ⟨div_pos (wpos _) (wpos _), (div_le_one (wpos i)).mpr ?_⟩
    let k := i % (n : ℤ)
    have hk : 0 ≤ k := Int.emod_nonneg _ hz.ne'
    have hkn : k < n := Int.emod_lt_of_pos _ hz
    have eq : w k = w i := by
      simp [w,Lib.PolygonMotion.edgeVelocity,Lib.PolygonMotion.vertex,k,n,Int.emod_add_emod]
    simpa only [Int.toNat_of_nonneg hk, eq] using hle ⟨k.toNat,by omega⟩ (Finset.mem_univ _)
  let u (k : ℤ) := speed k • w k
  have uper : Periodic u (n : ℤ) := fun i => by simp only [u,sper i,wper i]
  have normu (i : ℤ) : ‖u i‖ = δ := by
    change ‖speed i • w i‖ = δ
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (hs i).1, div_mul_cancel₀ _ (wpos i).ne']
  have proj (i : ℤ) : ∃ L : R3 →L[ℝ] ℝ, L (u (i-1)) = 1 ∧ L (u i) = 1 := by
    apply unit_speed_projection _ _ ((normu _).trans (normu _).symm)
    obtain ⟨L,m,hm,ha,hb⟩ := Lib.PolygonMotion.positive_corner P simple i
    have pos : 0 < L (u (i-1)+u i) := by
      simp only [map_add,u,map_smul,smul_eq_mul]
      exact add_pos (mul_pos (hs _).1 (hm.trans ha)) (mul_pos (hs _).1 (hm.trans hb))
    intro eq
    simp [eq] at pos
  let p := edgePath v ∘ edgeTime speed
  have pp : ∀ t, edgePath v t = plCurve P.vertices t := fun t => (Lib.PolygonMotion.pl_floor P t).symm
  have per : Periodic p (n : ℝ) := fun t => by
    simp only [p,comp_apply, edgeTime_period sper,pp]
    exact Lib.PolygonMotion.pl_periodic P _
  have pi : InjOn p (Ico 0 n) := by
    intro x hx y hy eq
    apply edgeTime_injective speed hs
    apply simple _ _ ((edgeTime_mem speed hs n x).mpr hx) ((edgeTime_mem speed hs n y).mpr hy)
    simpa only [p,comp_apply,pp] using eq
  have atInt (i : ℤ) : p i = v i := by simp only [p,comp_apply,edgeTime_int,edgePath_int]
  have cornerAtInt (k : ℤ) : p =ᶠ[𝓝 (k : ℝ)] fun s => corner (v k) (u (k-1)) (u k) (s-k) := by
    simpa only [u,w,Lib.PolygonMotion.edgeVelocity,sub_add_cancel] using speedPath_corner v speed hs k
  let S := Finset.univ.image (fun i : Fin n => v i.val)
  have inS (k : ℤ) : v k ∈ S := by
    let j := k % (n : ℤ)
    have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne')
    have hjn : j < n := Int.emod_lt_of_pos _ hz
    refine Finset.mem_image.mpr ⟨⟨j.toNat,by omega⟩,Finset.mem_univ _,?_⟩
    change v (j.toNat : ℤ) = v k
    simp [hj,j,v,n,Lib.PolygonMotion.vertex]
  have corn : ∀ c ∈ S, hasCornerAt p (Icc 0 n) c := by
    rintro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    let k : ℤ := i.val
    obtain ⟨L,ha,hb⟩ := proj k
    refine ⟨_,_,L,ha,hb,?_⟩
    intro t _ eq
    have hk : (k : ℝ) ∈ Ico 0 (n : ℝ) := ⟨by dsimp [k]; positivity, by dsimp [k]; exact_mod_cast i.isLt⟩
    obtain ⟨m,hm⟩ := period_fiber hr per pi hk (eq.trans (atInt k).symm)
    let j : ℤ := k + m*n
    have hj : (j : ℝ) = t := by simpa [j,Int.cast_add,Int.cast_mul] using hm.symm
    rw [← hj]
    have hj' : j-1 = k-1 + m*n := by dsimp [j]; ring
    have hjv : v j = v k := (vper.int_mul m) _
    have hju : u j = u k := (uper.int_mul m) _
    have hju' : u (j-1) = u (k-1) := hj' ▸ (uper.int_mul m) _
    exact (cornerAtInt j).trans (Eventually.of_forall fun s => by
      rw [hjv,hju,hju'])
  obtain ⟨A,hA,regular⟩ := round_relative isCompact_Icc closed S (by
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact away _ (vmem _)) p (continuous_speedPath _ _ hs) corn (by
      intro t _ hout
      apply speedPath_regular speed hs _ (norm_pos_iff.mp (wpos _))
      apply (Int.floor_le t).lt_of_ne
      intro eq
      exact hout (eq ▸ (atInt ⌊t⌋).symm ▸ inS ⌊t⌋))
  have hpi : InjOn (A.H 1 ∘ p) (Ico 0 (n : ℝ)) :=
    ((show LeftInverse (A.Hinv 1) (A.H 1) from A.inv_left 1).injective.injOn).comp pi (mapsTo_univ ..)
  obtain ⟨J,hJ⟩ := knot_of_period hr (A.H 1 ∘ p) (per.comp _) hpi regular
  refine ⟨J,A,?_,hA⟩
  rw [hJ, image_comp]
  dsimp only [p]
  rw [image_comp, edgeTime_image speed hs]
  exact congrArg (A.H 1 '' ·) (image_congr fun t _ => pp t)

private theorem vertex_mem {P : PLKnot} {x : R3} (hx : x ∈ P.vertices) : x ∈ P.image := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have ht : (i : ℝ) ∈ Ico 0 (P.vertices.length : ℝ) := ⟨by positivity, by exact_mod_cast hi⟩
  refine ⟨i,ht,?_⟩
  rw [Lib.PolygonMotion.pl_floor]
  simp [Lib.PolygonMotion.vertex, ← Int.natCast_mod, Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD, hi]

private theorem compact_image (P : PLKnot) : IsCompact P.image := by
  let q := edgePath (Lib.PolygonMotion.vertex P)
  have hpos : 0 < (P.vertices.length : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) P.three_le)
  have eq : P.image = q '' Icc 0 (P.vertices.length : ℝ) := by
    change plCurve P.vertices '' Ico _ _ = _
    have eqf : plCurve P.vertices = q := funext fun x => Lib.PolygonMotion.pl_floor P x
    rw [eqf]
    refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
    rintro _ ⟨x,hx,rfl⟩
    rcases hx.2.lt_or_eq with h | rfl
    · exact mem_image_of_mem _ ⟨hx.1,h⟩
    · exact ⟨0,⟨le_rfl,hpos⟩, by
        rw [← eqf]
        simpa only [zero_add] using ((Lib.PolygonMotion.pl_periodic P) 0).symm⟩
  rw [eq]
  exact isCompact_Icc.image (continuous_edgePath _)

/-- Simultaneous relative smoothing preserves the full ordered link. A closed
obstacle clear of the two vertex lists is fixed pointwise throughout. -/
theorem relative_pair (P Q : PLKnot) (hp : P.IsSimple) (hq : Q.IsSimple)
    (apart : Disjoint P.image Q.image) {K : Set R3} (hK : IsClosed K)
    (ap : ∀ x ∈ P.vertices, x ∉ K) (aq : ∀ x ∈ Q.vertices, x ∉ K) :
    ∃ (J L : Knot) (H : TopAmbientIsotopy), H.H 1 '' P.image = range J.curve ∧
      H.H 1 '' Q.image = range L.curve ∧ ∀ t, EqOn (H.H t) id K := by
  obtain ⟨J,A,hJ,fixA⟩ := relative_representative P hp (hK.union (compact_image Q).isClosed)
    (fun x hx => not_or_intro (ap x hx) (Set.disjoint_left.mp apart (vertex_mem hx)))
  have eqQ : A.H 1 '' Q.image = Q.image :=
    ((fixA 1).mono subset_union_right).image_eq.trans (image_id _)
  have dis : Disjoint (range J.curve) Q.image := by
    rw [hJ, ← eqQ]
    exact Set.disjoint_image_of_injective (LeftInverse.injective (A.inv_left 1)) apart
  have cl : IsClosed (range J.curve) := by
    rw [hJ]
    exact ((compact_image P).image (A.continuous.uncurry_left 1)).isClosed
  obtain ⟨L,B,hL,fixB⟩ := relative_representative Q hq (hK.union cl)
    (fun x hx => not_or_intro (aq x hx) (Set.disjoint_left.mp dis.symm (vertex_mem hx)))
  refine ⟨J,L,compIsotopy B A,?_,?_,?_⟩
  · change (B.H 1 ∘ A.H 1) '' _ = _
    rw [image_comp, ← hJ, ((fixB 1).mono subset_union_right).image_eq, image_id]
  · change (B.H 1 ∘ A.H 1) '' _ = _
    rw [image_comp,eqQ,hL]
  · intro t x hx
    change B.H t (A.H t x) = x
    rw [show A.H t x = x from fixA t (Or.inl hx)]
    exact fixB t (Or.inl hx)

end Submission.Lib.RelativePolygonRounding
