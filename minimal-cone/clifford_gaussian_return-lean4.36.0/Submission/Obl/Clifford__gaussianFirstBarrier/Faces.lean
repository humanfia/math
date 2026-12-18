import Submission.Obl.Clifford__gaussianFirstBarrier.Stationary

/-! ## On each side the missing derivative has a positive drift -/
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordDrivenTriangle (K gap weight)
open Submission.Lib.CliffordSupport.Quadratic (bias)
open Submission.Lib.CliffordSignedSystem (L P Q)
open Submission.Lib.CliffordStripCommute (along_line)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

def incline (p : Grid) (i j : ℝ) : Grid := {p with u := p.u+i, v := p.v+j}

theorem size_left (r : ℝ) (p : Grid) :
    size r (-r) p = X r (-r) p := by
  simp only [size,X,D,x,y,o,down,Grid.b,Grid.c,L,K,weight,bias]
  ring

theorem size_right (r : ℝ) (p : Grid) :
    size r r p = Y r r p := by
  rw [Y_eq]
  simp only [size,D,x,y,o,up,Grid.b,Grid.c,L,K,weight,bias]
  ring

/- On q = r, changing the missing slope sends b to b+h and c to c-h.
   Both s = a+r*(b+c) and the axial component d are unchanged. -/
private def faceM (r a : ℝ) := 4*K r a*(1-r)^2*gap r a
private def faceL (r a d : ℝ) := K r a*gap r a + r*(1-r)^2*d^2

private theorem face_square (r a s d : ℝ) (hd : d = K r a*(a-2*s)) :
    faceM r a*s^2 = (r-2)*r*(a^2*faceL r a d - (1-r)^2*d^2) +
      (1-r*a^2)*((1-r)^2*d-K r a*a)^2 := by
  have hg : gap r a = (1-r*a^2)*K r a := by unfold gap K; ring
  rw [faceM,faceL,hg,hd]
  ring

private theorem zeroPart_shift (r a s v n d h : ℝ)
    (hd : d = K r a*(a-2*s)) (ha : 2*r*n+K r a*a-2*v = d) :
    zeroPart r r a (v-r*h) (n-h) d (faceL r a d) =
      zeroPart r r a v n d (faceL r a d) - (8*faceL r a d+2*r*faceM r a*s^2)*h := by
  have he (u z : ℝ) (hu : 2*r*z+K r a*a-2*u = d) :
      (r^2*(2*z+(r-2)*d)^2+4*u^2)*(1-r*a^2)-4*(2*z+(r-2)*d)*u*(r-r^2*a^2) =
      (1-r*a^2)*((1-r)^2*d-K r a*a)^2 := by
    have hw : r*(2*z+(r-2)*d)-2*u = (1-r)^2*d-K r a*a := by
      linear_combination hu
    rw [← hw]
    ring
  have hb : 2*r*(n-h)+K r a*a-2*(v-r*h) = d := by linear_combination ha
  simp only [zeroPart,he v n ha,he (v-r*h) (n-h) hb]
  linear_combination 2*r*h*face_square r a s d hd

private theorem face_axial (r a b c : ℝ) :
    2*r*n₀ r a b (a+r*c)+K r a*a-2*(a+r*c) = K r a*(a-2*(a+r*(b+c))) := by
  unfold n₀ K
  ring

private theorem face_length (r a b c : ℝ) :
    L 0 r r a (r*b) (a+r*c) = faceL r a (K r a*(a-2*(a+r*(b+c)))) := by
  simp only [L,faceL,bias,weight,K]
  ring

private theorem face_low (r a b c : ℝ) :
    let v := a+r*c
    let s := a+r*(b+c)
    let d := K r a*(a-2*s)
    low r r a b c v =
      K r a * (2*faceM r a*b+2*(faceM r a-4*gap r a)*c) + 2*faceM r a*v*s^2 -
        zeroPart r r a v (n₀ r a b v) d (faceL r a d) := by
  have hd : axial r a (n₀ r a b (a+r*c)) (a+r*c) = K r a*(a-2*(a+r*(b+c))) := by
    rw [← face_axial,axial]
    ring
  have h₁ : m₁ r r a b (a+r*c) = faceM r a := by
    simp only [m₁,faceM,weight,sub_self,zero_mul,add_zero,sub_zero]
    ring
  have h₂ : m₂ r r a b = faceM r a-4*gap r a := by
    simp only [m₂,faceM,weight,bias,K,sub_self,zero_mul,mul_zero,add_zero]
    ring
  have hp : P 0 r r a (a+r*c) = r*faceM r a := by
    simp only [P,faceM,weight,sub_self,zero_mul,add_zero]
    ring
  have hq : Q 0 r r a (r*b) = r*faceM r a := by
    simp only [Q,faceM,weight,bias,K,sub_self,zero_mul,mul_zero,add_zero]
    ring
  simp only [low,hd,h₁,h₂,hp,hq,face_length]
  ring

private theorem low_shift (r a b c h : ℝ) :
    low r r a (b+h) (c-h) (a+r*(c-h)) =
      low r r a b c (a+r*c) + 8*(L 0 r r a (r*b) (a+r*c)+K r a*gap r a)*h := by
  have hn : n₀ r a (b+h) (a+r*c-r*h) = n₀ r a b (a+r*c)-h := by
    unfold n₀ K
    ring
  simp only [face_low,face_length]
  simp only [show b+h+(c-h) = b+c by ring,
    show a+r*(c-h) = a+r*c-r*h by ring,hn]
  rw [zeroPart_shift r a (a+r*(b+c)) (a+r*c) _ _ h rfl (face_axial ..)]
  ring

theorem right (r : ℝ) (p : Grid) (j : ℝ) :
    rest r r (incline p 0 j) = rest r r p + 4*(Y r r p+D r r p)*j := by
  rw [← size_right,rest,rest,show (incline p 0 j).b = p.b+j/2 by
    simp only [incline,Grid.b]; ring,show (incline p 0 j).c = p.c-j/2 by
    simp only [incline,Grid.c]; ring]
  change low r r p.a _ _ (p.a+r*_) = _
  rw [low_shift,size,D]
  ring

private def mirror (p : Grid) : Grid := {p with u := p.v, v := p.u}

private theorem rest_mirror (r : ℝ) (p : Grid) : rest r (-r) p = rest r r (mirror p) := by
  have h : (mirror p).b = p.b := by simp [mirror,Grid.b,add_comm]
  have k : (mirror p).c = -p.c := by simp only [mirror,Grid.c]; ring
  rw [rest,rest,h,k]
  simp only [show (mirror p).a = p.a from rfl,neg_mul,mul_neg]
  simp only [low,zeroPart,m₁,m₂,P,Q,gap,L,neg_sq,neg_mul,mul_neg,neg_neg,← neg_add]

theorem left (r : ℝ) (p : Grid) (i : ℝ) :
    rest r (-r) (incline p i 0) = rest r (-r) p + 4*(X r (-r) p+D r (-r) p)*i := by
  have hx : X r (-r) p = Y r r (mirror p) := by
    simp only [X,Y_eq,D,gap,x,y,up,down,mirror,neg_sq]
    ring
  have hd : D r (-r) p = D r r (mirror p) := by simp only [D,gap,mirror,neg_sq]
  rw [rest_mirror,rest_mirror,hx,hd]
  exact right r (mirror p) i

variable {f : ℝ × ℝ → ℝ} {r q t i j w : ℝ} {p z : Grid}

theorem incline_eq (f : Function2) (t : ℝ) (hq : q ≠ 0) (p : Grid)
    (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0) :
    eqn f t r q (incline p i j) =
      eqn f t r q p + 4*X r q p*i + 4*Y r q p*j := by
  rcases hu with hu|rfl <;> rcases hv with hv|rfl
  · unfold x at hu; unfold y at hv; exfalso; apply hq; linarith
  · have he : q = -r := by unfold x at hu; linarith
    subst q
    have hx : X r (-r) (incline p i 0) = X r (-r) p := by
      simp [X,D,down,o,incline]
    have hy : Y r (-r) (incline p i 0) = Y r (-r) p := by
      rw [Y,Y,hu]
      simp [D,incline]
    rw [eqn,eqn,left,loadAt,loadAt,size_left,size_left,hx,form,form,hy,hx,hu]
    have hr : r ≠ 0 := neg_ne_zero.mp hq
    simp only [Grid.c,incline,D,zero_mul,mul_zero,add_zero]
    field_simp
    ring
  · have he : q = r := by unfold y at hv; linarith
    subst q
    have hx : X r r (incline p 0 j) = X r r p := by
      rw [X,X,hv]
      simp [D,o,incline]
    have hy : Y r r (incline p 0 j) = Y r r p := by
      simp [Y,D,up,o,incline]
    rw [eqn,eqn,right,loadAt,loadAt,size_right,size_right,hy,form,form,hy,hx,hv]
    simp only [Grid.c,incline,D,zero_mul,mul_zero,add_zero]
    field_simp
    ring
  · simp [incline]

def shift (p : Grid) (i j w : ℝ) : Grid := {p with i := p.i+i, j := p.j+j, h := p.h+w}

theorem adjust (f : Function2) (t r q : ℝ) (p : Grid) (i j w : ℝ) :
    eqn f t r q (shift p i j w) = eqn f t r q p + form r q p i j w := by
  change form r q p (p.i+i) (p.j+j) (p.h+w) + rest r q p +
    8*r*D r q p*(p.c/q) + loadAt f t r q p = _
  have he : form r q p (p.i+i) (p.j+j) (p.h+w) =
      form r q p p.i p.j p.h + form r q p i j w := by unfold form; ring
  rw [he,eqn]
  ring

theorem shift_value (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0) :
    eqn f t r q (shift p i j w) = eqn f t r q p + 4*y r q*Y r q p*w := by
  rw [adjust,form]
  rcases hu with h|h <;> rcases hv with h'|h' <;> rw [h,h'] <;> ring

theorem shifted_form (p : Grid) (r q i j w a b c : ℝ) :
    form r q (shift p i j w) a b c = form r q p a b c := rfl

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
