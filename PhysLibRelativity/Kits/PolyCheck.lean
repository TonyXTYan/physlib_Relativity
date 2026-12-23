/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two tools for bounds on a box

`sin_taylor`, `cos_taylor`: on `x ≥ 0` the Taylor sums of `sin` and `cos` lie alternately above and below.

`check_sound`: a polynomial in two variables with integer coefficients is `≥ 0` on the unit square if `check` says so. It
cuts the square in halves until the constant term outweighs all the negative coefficients. The kernel runs it, on
integers, so nothing is rounded and no axiom is added.
-/

namespace PhysLibRelativity.Kits.PolyCheck

open Real

/-! ### Taylor sums -/

noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial
noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial

lemma sinT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  refine (HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1) ^ k)).div_const _).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]; push_cast
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma cosT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n x) x := by
  have e : cosT (n + 1) = fun x : ℝ => (∑ k ∈ Finset.range n, (-1) ^ (k + 1) * x ^ (2 * (k + 1)) / (2 * (k + 1)).factorial) + 1 := by
    funext x; unfold cosT; rw [Finset.sum_range_succ']; simp
  rw [e]
  refine ((HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1) ^ (k + 1))).div_const _).add_const 1).congr_deriv ?_
  unfold sinT
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ]; push_cast
  have : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp; ring

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0) (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [interior_Ici] at hx; rw [(hf x).deriv]; exact h x (le_of_lt hx)
  exact h0.trans (this (Set.mem_Ici.mpr le_rfl) hx hx)

lemma taylor (n : ℕ) : (∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cos x - cosT (n + 1) x)) ∧ ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (sin x - sinT (n + 1) x) := by
  have step : ∀ n, (∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cos x - cosT (n + 1) x)) → ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (sin x - sinT (n + 1) x) :=
    fun n h x hx => nonneg_of_deriv (f := fun x => (-1) ^ (n + 1) * (sin x - sinT (n + 1) x)) (by simp [sinT])
      (fun x => ((hasDerivAt_sin x).sub (sinT_deriv (n + 1) x)).const_mul _) h hx
  induction n with
  | zero =>
    have h : ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (0 + 1) * (cos x - cosT (0 + 1) x) := fun x _ => by
      have := cos_le_one x; simp [cosT]; linarith
    exact ⟨h, step 0 h⟩
  | succ n ih =>
    have h : ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (n + 1 + 1) * (cos x - cosT (n + 1 + 1) x) := fun x hx =>
      nonneg_of_deriv (f := fun x => (-1) ^ (n + 1 + 1) * (cos x - cosT (n + 1 + 1) x)) (by simp [cosT, Finset.sum_range_succ'])
        (fun x => ((hasDerivAt_cos x).sub (cosT_deriv (n + 1) x)).const_mul _) (fun x hx => by
          have := ih.2 x hx; rw [pow_succ]; linarith) hx
    exact ⟨h, step _ h⟩

/-- An odd number of terms is above, an even number below. -/
theorem sin_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : sinT (2 * n + 2) x ≤ sin x ∧ sin x ≤ sinT (2 * n + 1) x := by
  have h1 := (taylor (2 * n + 1)).2 x hx
  have h2 := (taylor (2 * n)).2 x hx
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul] at h1
  rw [pow_succ, pow_mul] at h2
  norm_num at h1 h2
  exact ⟨by rwa [show 2 * n + 2 = 2 * (n + 1) by ring], h2⟩

theorem cos_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : cosT (2 * n + 2) x ≤ cos x ∧ cos x ≤ cosT (2 * n + 1) x := by
  have h1 := (taylor (2 * n + 1)).1 x hx
  have h2 := (taylor (2 * n)).1 x hx
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul] at h1
  rw [pow_succ, pow_mul] at h2
  norm_num at h1 h2
  exact ⟨by rwa [show 2 * n + 2 = 2 * (n + 1) by ring], h2⟩

/-! ### Polynomials as lists of coefficients, lowest first -/

def ev (l : List ℤ) (x : ℝ) : ℝ := l.foldr (fun c r => c + x * r) 0
@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (c : ℤ) (l : List ℤ) (x : ℝ) : ev (c :: l) x = c + x * ev l x := rfl

def add : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: add l m
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => add (smul a m) (0 :: mul l m)
/-- `cⁿ l((a + b u)/c)` for `l` of at most `n + 1` coefficients -/
def comp (a b c : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, h :: _ => [h]
  | n + 1, h :: t => let r := comp a b c n t; add [h * c ^ (n + 1)] (add (smul a r) (0 :: smul b r))

lemma ev_add : ∀ (l m : List ℤ) (x : ℝ), ev (add l m) x = ev l x + ev m x
  | [], m, x => by simp [add]
  | a :: l, [], x => by simp [add]
  | a :: l, b :: m, x => by rw [add, ev_cons, ev_add l m, ev_cons, ev_cons]; push_cast; ring
lemma ev_smul (c : ℤ) (l : List ℤ) (x : ℝ) : ev (smul c l) x = c * ev l x := by
  induction l with
  | nil => simp [smul]
  | cons a l ih => rw [show smul c (a :: l) = (c * a) :: smul c l from rfl, ev_cons, ih, ev_cons]; push_cast; ring
lemma ev_mul (l m : List ℤ) (x : ℝ) : ev (mul l m) x = ev l x * ev m x := by
  induction l with
  | nil => simp [mul]
  | cons a l ih => rw [mul, ev_add, ev_smul, ev_cons, ih, ev_cons]; push_cast; ring
lemma ev_comp {a b c : ℤ} (hc : (c : ℝ) ≠ 0) (u : ℝ) : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n + 1 →
    ev (comp a b c n l) u = c ^ n * ev l ((a + b * u) / c)
  | n, [], _ => by simp [comp]
  | 0, h :: t, hl => by
    have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [comp, this]
  | n + 1, h :: t, hl => by
    rw [comp]
    simp only [ev_add, ev_cons, ev_smul, ev_nil]
    rw [ev_comp hc u n t (by simpa using hl)]
    push_cast; field_simp; ring

/-! ### In two variables: the outer list is in `y` -/

def ev2 (p : List (List ℤ)) (x y : ℝ) : ℝ := p.foldr (fun c r => ev c x + y * r) 0
@[simp] lemma ev2_nil (x y : ℝ) : ev2 [] x y = 0 := rfl
@[simp] lemma ev2_cons (c : List ℤ) (p : List (List ℤ)) (x y : ℝ) : ev2 (c :: p) x y = ev c x + y * ev2 p x y := rfl

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => add a b :: add2 l m
def smul2 (c : List ℤ) (p : List (List ℤ)) : List (List ℤ) := p.map (mul c)
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: l, m => add2 (smul2 a m) ([] :: mul2 l m)
def compY (a b c : ℤ) : ℕ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | 0, h :: _ => [h]
  | n + 1, h :: t => let r := compY a b c n t; add2 [smul (c ^ (n + 1)) h] (add2 (r.map (smul a)) ([] :: r.map (smul b)))

lemma ev2_add : ∀ (l m : List (List ℤ)) (x y : ℝ), ev2 (add2 l m) x y = ev2 l x y + ev2 m x y
  | [], m, x, y => by simp [add2]
  | a :: l, [], x, y => by simp [add2]
  | a :: l, b :: m, x, y => by rw [add2, ev2_cons, ev2_add l m, ev_add, ev2_cons, ev2_cons]; ring
lemma ev2_smul (c : List ℤ) (p : List (List ℤ)) (x y : ℝ) : ev2 (smul2 c p) x y = ev c x * ev2 p x y := by
  induction p with
  | nil => simp [smul2]
  | cons a l ih => rw [show smul2 c (a :: l) = mul c a :: smul2 c l from rfl, ev2_cons, ih, ev2_cons, ev_mul]; ring
lemma ev2_map (c : ℤ) (p : List (List ℤ)) (x y : ℝ) : ev2 (p.map (smul c)) x y = c * ev2 p x y := by
  induction p with
  | nil => simp
  | cons a l ih => rw [List.map_cons, ev2_cons, ih, ev2_cons, ev_smul]; ring
lemma ev2_mul (l m : List (List ℤ)) (x y : ℝ) : ev2 (mul2 l m) x y = ev2 l x y * ev2 m x y := by
  induction l with
  | nil => simp [mul2]
  | cons a l ih => rw [mul2, ev2_add, ev2_smul, ev2_cons, ih, ev2_cons]; simp; ring
lemma ev2_compY {a b c : ℤ} (hc : (c : ℝ) ≠ 0) (x u : ℝ) : ∀ (n : ℕ) (p : List (List ℤ)), p.length ≤ n + 1 →
    ev2 (compY a b c n p) x u = c ^ n * ev2 p x ((a + b * u) / c)
  | n, [], _ => by simp [compY]
  | 0, h :: t, hl => by
    have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [compY, this]
  | n + 1, h :: t, hl => by
    rw [compY]
    simp only [ev2_add, ev2_cons, ev2_map, ev2_nil, ev_smul, ev_nil]
    rw [ev2_compY hc x u n t (by simpa using hl)]
    push_cast; field_simp; ring
def compX (a b c : ℤ) (n : ℕ) (p : List (List ℤ)) : List (List ℤ) := p.map (comp a b c n)
lemma ev2_compX {a b c : ℤ} (hc : (c : ℝ) ≠ 0) (u y : ℝ) (n : ℕ) (p : List (List ℤ)) (hp : ∀ l ∈ p, l.length ≤ n + 1) :
    ev2 (compX a b c n p) u y = c ^ n * ev2 p ((a + b * u) / c) y := by
  induction p with
  | nil => simp [compX]
  | cons l p ih =>
    rw [show compX a b c n (l :: p) = comp a b c n l :: compX a b c n p from rfl, ev2_cons, ev2_cons,
      ih fun l hl => hp l (List.mem_cons_of_mem _ hl), ev_comp hc u n l (hp l List.mem_cons_self)]; ring

/-! ### The test -/

/-- The sum of the negative coefficients -/
def low (l : List ℤ) : ℤ := l.foldr (fun c r => min c 0 + r) 0
def low2 (p : List (List ℤ)) : ℤ := p.foldr (fun c r => low c + r) 0

lemma low_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : List ℤ) : (low l : ℝ) ≤ ev l x ∧ (low l : ℝ) ≤ 0 := by
  induction l with
  | nil => simp [low]
  | cons a l ih =>
    rw [show low (a :: l) = min a 0 + low l from rfl, ev_cons]; push_cast
    have := min_le_left (a : ℝ) 0; have := min_le_right (a : ℝ) 0
    refine ⟨?_, by linarith⟩
    have : (low l : ℝ) ≤ x * ev l x := by nlinarith
    linarith
lemma low2_le {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k0 : 0 ≤ y) (k1 : y ≤ 1) (p : List (List ℤ)) :
    (low2 p : ℝ) ≤ ev2 p x y ∧ (low2 p : ℝ) ≤ 0 := by
  induction p with
  | nil => simp [low2]
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := low_le h0 h1 a
    rw [show low2 (a :: l) = low a + low2 l from rfl, ev2_cons]; push_cast
    refine ⟨?_, by linarith⟩
    have : (low2 l : ℝ) ≤ y * ev2 l x y := by nlinarith
    linarith

/-- The constant term outweighs the negative coefficients. -/
def fine : List (List ℤ) → Bool
  | (c :: l) :: p => decide (0 ≤ c + low l + low2 p)
  | _ => false
lemma fine_sound {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k0 : 0 ≤ y) (k1 : y ≤ 1) {p : List (List ℤ)} (h : fine p = true) : 0 ≤ ev2 p x y := by
  match p with
  | [] => simp
  | [] :: _ => simp [fine] at h
  | (c :: l) :: p =>
    have h : 0 ≤ c + low l + low2 p := by simpa [fine] using h
    have h : (0 : ℝ) ≤ c + low l + low2 p := by exact_mod_cast h
    obtain ⟨a1, a2⟩ := low_le h0 h1 l
    obtain ⟨b1, b2⟩ := low2_le h0 h1 k0 k1 p
    rw [ev2_cons, ev_cons]; nlinarith

/-- `n` and `m` are the degrees in `x` and `y`. Every third cut is across `y`. -/
def check (n m : ℕ) : ℕ → List (List ℤ) → Bool
  | 0, p => fine p
  | k + 1, p => fine p || if k % 3 = 0
      then check n m k (compY 0 1 2 m p) && check n m k (compY 1 1 2 m p)
      else check n m k (compX 0 1 2 n p) && check n m k (compX 1 1 2 n p)

def small (n m : ℕ) (p : List (List ℤ)) : Prop := p.length ≤ m + 1 ∧ ∀ l ∈ p, l.length ≤ n + 1

lemma length_add : ∀ (l m : List ℤ), (add l m).length = max l.length m.length
  | [], m => by simp [add]
  | a :: l, [] => by simp [add]
  | a :: l, b :: m => by simp [add, length_add l m]
lemma length_comp (a b c : ℤ) : ∀ (n : ℕ) (l : List ℤ), (comp a b c n l).length ≤ n + 1
  | n, [] => by simp [comp]
  | 0, h :: t => by simp [comp]
  | n + 1, h :: t => by have := length_comp a b c n t; simp [comp, length_add, smul]; omega
lemma mem_add2 {n : ℕ} : ∀ (l m : List (List ℤ)), (∀ a ∈ l, a.length ≤ n) → (∀ a ∈ m, a.length ≤ n) → ∀ a ∈ add2 l m, a.length ≤ n
  | [], m, _, h, a, ha => by rw [add2] at ha; exact h a ha
  | b :: l, [], h, _, a, ha => h a (by simpa [add2] using ha)
  | b :: l, c :: m, h, k, a, ha => by
    rw [add2, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [length_add]; exact max_le (h b List.mem_cons_self) (k c List.mem_cons_self)
    · exact mem_add2 l m (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun a ha => k a (List.mem_cons_of_mem _ ha)) a ha
lemma length_add2 : ∀ (l m : List (List ℤ)), (add2 l m).length = max l.length m.length
  | [], m => by simp [add2]
  | a :: l, [] => by simp [add2]
  | a :: l, b :: m => by simp [add2, length_add2 l m]
lemma small_compX {a b c : ℤ} {n m : ℕ} {p : List (List ℤ)} (h : small n m p) : small n m (compX a b c n p) :=
  ⟨by simpa [compX] using h.1, fun l hl => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl; exact length_comp _ _ _ _ _⟩
lemma small_compY {a b c : ℤ} {n : ℕ} : ∀ (m : ℕ) (p : List (List ℤ)), (∀ l ∈ p, l.length ≤ n + 1) → small n m (compY a b c m p)
  | m, [], _ => by simp [compY, small]
  | 0, h :: t, hp => by simpa [compY, small] using hp h List.mem_cons_self
  | m + 1, h :: t, hp => by
    obtain ⟨r1, r2⟩ := small_compY (a := a) (b := b) (c := c) m t fun l hl => hp l (List.mem_cons_of_mem _ hl)
    have hm : ∀ c : ℤ, ∀ l ∈ (compY a b c m t).map (smul c), True := fun _ _ _ => trivial
    have key : ∀ d : ℤ, ∀ l ∈ (compY a b c m t).map (smul d), l.length ≤ n + 1 := fun d l hl => by
      obtain ⟨l', h', rfl⟩ := List.mem_map.mp hl; simpa [smul] using r2 l' h'
    refine ⟨by simp [compY, length_add2]; omega, ?_⟩
    rw [compY]
    refine mem_add2 _ _ ?_ (mem_add2 _ _ (key a) ?_)
    · intro l hl; rw [List.mem_singleton] at hl; subst hl; simpa [smul] using hp h List.mem_cons_self
    · intro l hl; rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact key b l hl

theorem check_sound {n m : ℕ} : ∀ (k : ℕ) (p : List (List ℤ)), small n m p → check n m k p = true →
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ ev2 p x y
  | 0, p, _, h, x, y, h0, h1, k0, k1 => fine_sound h0 h1 k0 k1 h
  | k + 1, p, hp, h, x, y, h0, h1, k0, k1 => by
    rw [check, Bool.or_eq_true] at h
    rcases h with h | h
    · exact fine_sound h0 h1 k0 k1 h
    split_ifs at h with hk
    · rw [Bool.and_eq_true] at h
      rcases le_total y (1 / 2) with hy | hy
      · have := check_sound k _ (small_compY m p hp.2) h.1 x (2 * y) h0 h1 (by linarith) (by linarith)
        rw [ev2_compY (by norm_num) _ _ _ _ hp.1] at this
        have e : (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * y)) / ((2 : ℤ) : ℝ) = y := by push_cast; ring
        rw [e] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
      · have := check_sound k _ (small_compY m p hp.2) h.2 x (2 * y - 1) h0 h1 (by linarith) (by linarith)
        rw [ev2_compY (by norm_num) _ _ _ _ hp.1] at this
        have e : (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * y - 1)) / ((2 : ℤ) : ℝ) = y := by push_cast; ring
        rw [e] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
    · rw [Bool.and_eq_true] at h
      rcases le_total x (1 / 2) with hy | hy
      · have := check_sound k _ (small_compX hp) h.1 (2 * x) y (by linarith) (by linarith) k0 k1
        rw [ev2_compX (by norm_num) _ _ _ _ hp.2] at this
        have e : (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * x)) / ((2 : ℤ) : ℝ) = x := by push_cast; ring
        rw [e] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
      · have := check_sound k _ (small_compX hp) h.2 (2 * x - 1) y (by linarith) (by linarith) k0 k1
        rw [ev2_compX (by norm_num) _ _ _ _ hp.2] at this
        have e : (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * x - 1)) / ((2 : ℤ) : ℝ) = x := by push_cast; ring
        rw [e] at this; exact nonneg_of_mul_nonneg_right this (by positivity)

end PhysLibRelativity.Kits.PolyCheck
