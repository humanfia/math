import Lemmas.AlbertOrbitCoordinates
import Lemmas.CompactConstrainedOrbit
namespace F4InstantonComplex
noncomputable section
abbrev OpV := V →L[ℝ] V
def liftOp (T : OpV) (p : AC) : AC := (p.1, T p.2)
def cMul (p q : AC) := EX (jmul (DX p) (DX q))
def cSub (p q : AC) := EX ((DX p).sub (DX q))
def cDet (p : AC) := jdet (DX p)
private lemma propEX {S : Type*} [TopologicalSpace S] (X : S → Albert)
    (ha : Continuous (fun t => (X t).a)) (hb : Continuous (fun t => (X t).b)) (hc : Continuous (fun t => (X t).c))
    (hx : ∀ i, Continuous (fun t => (X t).x i)) (hy : ∀ i, Continuous (fun t => (X t).y i)) (hz : ∀ i, Continuous (fun t => (X t).z i)) : Continuous (fun t => EX (X t)) := by
  apply Continuous.prodMk
  · dsimp [EX, jtrace]; fun_prop
  · apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i
    dsimp; split_ifs <;> fun_prop
private lemma omul_cont : Continuous (fun p : Octonion × Octonion => omul p.1 p.2) := by
  apply continuous_pi; intro k; unfold omul; apply continuous_finsetSum; intro i _; apply continuous_finsetSum; intro j _
  split_ifs <;> fun_prop
private lemma conj_cont : Continuous oconj := by
  apply continuous_pi; intro i; unfold oconj; split_ifs <;> fun_prop
private lemma ocoord {S : Type*} [TopologicalSpace S] {f g : S → Octonion} (hf : Continuous f) (hg : Continuous g) (k : Fin 8) : Continuous (fun t => omul (f t) (g t) k) := (continuous_apply k).comp (omul_cont.comp (hf.prodMk hg))
private lemma ocprod {S : Type*} [TopologicalSpace S] {f g : S → Octonion} (hf : Continuous f) (hg : Continuous g) (k : Fin 8) : Continuous (fun t => omul (oconj (f t)) (oconj (g t)) k) := ocoord (conj_cont.comp hf) (conj_cont.comp hg) k
private lemma cMul_cont : Continuous (fun u : AC × AC => cMul u.1 u.2) := (by
  have ha : Continuous (fun p : AC => (DX p).a) := by dsimp [DX, toAlbert]; fun_prop
  have hb : Continuous (fun p : AC => (DX p).b) := by dsimp [DX, toAlbert]; fun_prop
  have hc : Continuous (fun p : AC => (DX p).c) := by dsimp [DX, toAlbert]; fun_prop
  have hx : Continuous (fun p : AC => (DX p).x) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have hy : Continuous (fun p : AC => (DX p).y) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have hz : Continuous (fun p : AC => (DX p).z) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have left {E : Type} [TopologicalSpace E] {f : AC → E} (hf : Continuous f) : Continuous (fun u : AC × AC => f u.1) := hf.comp continuous_fst
  have right {E : Type} [TopologicalSpace E] {f : AC → E} (hf : Continuous f) : Continuous (fun u : AC × AC => f u.2) := hf.comp continuous_snd
  have ev (i : Fin 8) : Continuous (fun x : Octonion => x i) := continuous_apply i
  have hd {f : AC → Octonion} (hf : Continuous f) : Continuous (fun u : AC × AC => odot (f u.1) (f u.2)) := by
    unfold odot
    apply continuous_finsetSum
    intro i _
    exact ((ev i).comp (left hf)).mul ((ev i).comp (right hf))
  have diag {a : AC → ℝ} {f g : AC → Octonion} (h : Continuous a) (hf : Continuous f) (hg : Continuous g) : Continuous (fun u : AC × AC => a u.1 * a u.2 + odot (f u.1) (f u.2) + odot (g u.1) (g u.2)) := by
    exact (((left h).mul (right h)).add (hd hf)).add (hd hg)
  have ho {f g h : AC → Octonion} {a b : AC → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (ha' : Continuous a) (hb' : Continuous b) (k : Fin 8) : Continuous (fun u : AC × AC => (1 / 2 : ℝ) * (omul (oconj (f u.1)) (oconj (g u.2)) k + omul (oconj (f u.2)) (oconj (g u.1)) k + (a u.1 + b u.1) * h u.2 k + (a u.2 + b u.2) * h u.1 k)) := by
    have h₁ := ocprod (left hf) (right hg) k
    have h₂ := ocprod (right hf) (left hg) k
    have h₃ := ((left ha').add (left hb')).mul ((ev k).comp (right hh))
    have h₄ := ((right ha').add (right hb')).mul ((ev k).comp (left hh))
    exact (((h₁.add h₂).add h₃).add h₄).const_mul (1 / 2 : ℝ)
  have da := diag ha hz hy
  have db := diag hb hz hx
  have dc := diag hc hy hx
  have ox := ho hz hy hx hb hc
  have oy := ho hx hz hy hc ha
  have oz := ho hy hx hz ha hb
  unfold cMul
  apply propEX (fun u : AC × AC => jmul (DX u.1) (DX u.2))
  all_goals dsimp only [jmul]
  · exact da
  · exact db
  · exact dc
  · exact ox
  · exact oy
  · exact oz
  )
private lemma cSub_cont : Continuous (fun u : AC × AC => cSub u.1 u.2) := by
  apply propEX
  all_goals dsimp [DX, toAlbert, Albert.sub]; fun_prop
private lemma cDet_cont : Continuous cDet := (by
  have ha : Continuous (fun p : AC => (DX p).a) := by dsimp [DX, toAlbert]; fun_prop
  have hb : Continuous (fun p : AC => (DX p).b) := by dsimp [DX, toAlbert]; fun_prop
  have hc : Continuous (fun p : AC => (DX p).c) := by dsimp [DX, toAlbert]; fun_prop
  have hx : Continuous (fun p : AC => (DX p).x) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have hy : Continuous (fun p : AC => (DX p).y) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have hz : Continuous (fun p : AC => (DX p).z) := by apply continuous_pi; intro i; dsimp [DX, toAlbert]; fun_prop
  have hd {f : AC → Octonion} (hf : Continuous f) : Continuous (fun p => odot (f p) (f p)) := by
    unfold odot
    apply continuous_finsetSum
    intro i _
    have he : Continuous (fun x : Octonion => x i) := continuous_apply i
    exact (he.comp hf).mul (he.comp hf)
  have hmul {f g : AC → Octonion} (hf : Continuous f) (hg : Continuous g) : Continuous (fun p => omul (f p) (g p)) := by
    apply continuous_pi
    intro i
    exact ocoord hf hg i
  have triple {f g h : AC → Octonion} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) : Continuous (fun p => (2 : ℝ) * omul (omul (f p) (g p)) (h p) 0) := by
    exact (ocoord (hmul hf hg) hh 0).const_mul (2 : ℝ)
  have det {a b c : AC → ℝ} {x y z : AC → Octonion} (a' : Continuous a) (b' : Continuous b) (c' : Continuous c) (x' : Continuous x) (y' : Continuous y) (z' : Continuous z) : Continuous (fun p => a p * b p * c p + 2 * omul (omul (z p) (x p)) (y p) 0 - a p * odot (x p) (x p) - b p * odot (y p) (y p) - c p * odot (z p) (z p)) := by
    have h₁ := ((a'.mul b').mul c').add (triple z' x' y')
    have h₂ := h₁.sub (a'.mul (hd x'))
    have h₃ := h₂.sub (b'.mul (hd y'))
    exact h₃.sub (c'.mul (hd z'))
  exact det ha hb hc hx hy hz
  )
def orbitConstraints : Set OpV := {T | (∀ p q, liftOp T (cMul p q) = cMul (liftOp T p) (liftOp T q)) ∧ (∀ p q, liftOp T (cSub p q) = cSub (liftOp T p) (liftOp T q)) ∧ ∀ p, cDet (liftOp T p) = cDet p}
def orbitGroup : Set (V ≃ₗᵢ[ℝ] V) := {g | g.toLinearIsometry.toContinuousLinearMap ∈ orbitConstraints}
private lemma lift_cont (p : AC) : Continuous (fun T => liftOp T p) := continuous_const.prodMk (continuous_id.clm_apply continuous_const)
theorem orbitConstraints_closed : IsClosed orbitConstraints := (by
  have closed₂ (m : AC → AC → AC) (hm : Continuous (fun u : AC × AC => m u.1 u.2)) : IsClosed {T : OpV | ∀ p q, liftOp T (m p q) = m (liftOp T p) (liftOp T q)} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro q
    exact isClosed_eq (lift_cont (m p q)) (hm.comp ((lift_cont p).prodMk (lift_cont q)))
  have closed₁ (d : AC → ℝ) (hd : Continuous d) : IsClosed {T : OpV | ∀ p, d (liftOp T p) = d p} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    exact isClosed_eq (hd.comp (lift_cont p)) (continuous_const (y := d p))
  exact (closed₂ cMul cMul_cont).inter ((closed₂ cSub cSub_cont).inter (closed₁ cDet cDet_cont))
  )
theorem compact_albert_orbit (x : V) : IsCompact ((fun g : V ≃ₗᵢ[ℝ] V => g x) '' orbitGroup) := compact_constrained_orbit _ orbitConstraints_closed x
end
end F4InstantonComplex
