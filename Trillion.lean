import Std
def digit (x k : Nat) := x / 10^k % 10
def bad (d : Nat) := d ≠ 1 ∧ d ≠ 7
theorem ending (n : Nat) : 7^n%100 = 1 ∨ 7^n%100 = 7 ∨ 7^n%100 = 49 ∨ 7^n%100 = 43 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with e|e|e|e <;> rw [e] <;> decide

def allowed (d : Nat) := d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9

theorem terminal (n k : Nat) (lower : ∀ i, i < k → ¬bad (digit (7^n) i)) :
    allowed (digit (7^n) k) := by
  have e := ending n
  by_cases hz : k=0
  · subst k; unfold allowed digit; simp only [Nat.pow_zero,Nat.div_one]; omega
  have u : digit (7^n) 0 = 1 ∨ digit (7^n) 0 = 7 := by
    have := lower 0 (by omega)
    unfold bad at this
    omega
  have t : digit (7^n) 1 = 0 := by
    unfold digit at *
    simp only [Nat.pow_one,Nat.pow_zero,Nat.div_one] at *
    omega
  have l : k ≤ 1 := by
    apply Nat.le_of_not_gt; intro h
    exact lower 1 (by omega) (by unfold bad; omega)
  unfold allowed
  rcases show k=0 ∨ k=1 by omega with h|h <;> subst k <;> omega

namespace Trillion
def M : Nat := 10^36
def limit : Nat := 10^12

def ok (d : Nat) := d == 0 || d == 1 || d == 3 || d == 7 || d == 9

-- The progression starts at a, has stride p, and carries 7^a and 7^p modulo M.
def walk : List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _ => false
  | m::ms, k, a, p, x, y =>
    let z := y^m % M
    m > 0 && M % 10^(k+1) == 0 && z % 10^(k+1) == 1 &&
    (List.range m).all fun j =>
      let b := a+p*j
      let w := x * (y^j % M) % M
      decide (b > limit) || !(ok (digit w k)) || walk ms (k+1) b (p*m) w z

def factors := [4,1,5,5,5] ++ List.replicate 31 10

theorem finiteCheck : walk factors 0 2 1 49 7 = true := by native_decide

theorem pm (a b m : Nat) : (a%m)^b%m = a^b%m := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]

theorem sameDigit (b p t k : Nat) (hd : 10^(k+1) ∣ M)
    (hp : 7^p % M % 10^(k+1) = 1) :
    digit (7^b%M) k = digit (7^(b+p*t)) k := by
  rw [Nat.mod_mod_of_dvd _ hd] at hp
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (7^_),
    ← Nat.pow_succ, Nat.mod_mod_of_dvd _ hd, Nat.pow_add 7, Nat.pow_mul,
    Nat.mul_mod (7^b), ← pm (7^p), hp, Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]

theorem sound (ms : List Nat) (k a p t : Nat) (bound : a+p*t ≤ limit)
    (pass : walk ms k a p (7^a%M) (7^p%M) = true)
    (h : ∀ i, i < k+ms.length → allowed (digit (7^(a+p*t)) i)) : False := by
  induction ms generalizing k a p t with
  | nil => simp [walk] at pass
  | cons m ms ih =>
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at pass
    obtain ⟨⟨⟨pos,divides⟩,period⟩,children⟩ := pass
    let j := t%m
    have split : a+p*t = a+p*j+p*m*(t/m) := by
      rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [split] at bound h
    have child := children j (List.mem_range.mpr (Nat.mod_lt t pos))
    rw [pm, ← Nat.pow_mul] at period
    rw [pm, ← Nat.pow_mul, ← Nat.mul_mod, ← Nat.pow_add, pm, ← Nat.pow_mul] at child
    have d := h k (by simp)
    rw [← sameDigit _ _ _ _ (Nat.dvd_of_mod_eq_zero divides) period] at d
    have good : ok (digit (7^(a+p*j)%M) k) = true := by
      rcases d with e|e|e|e|e <;> simp [ok,e]
    have low : ¬ a+p*j > limit := by omega
    simp [low, good] at child
    exact ih (k+1) (a+p*j) (p*m) (t/m) bound child (fun i hi => h i (by simp; omega))

theorem forbidden (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 10^12) :
    ∃ i, i < 36 ∧ ¬ allowed (digit (7^n) i) := by
  apply Classical.byContradiction
  intro neg
  apply sound factors 0 2 1 (n-2) (by unfold limit; omega) finiteCheck
  intro i hi'
  rw [show 2+1*(n-2)=n by omega]
  exact Classical.byContradiction fun hn => neg ⟨i,by exact hi',hn⟩

set_option exponentiation.threshold 500000 in
theorem comparison : 10^422549 ≤ 7^500000 := by decide

def minimum : Nat := 845098000001

theorem scale (u v t n w : Nat) (cmp : 10^u ≤ 7^v) (large : v*t ≤ n)
    (fits : 7^n < 10^w) : u*t < w := by
  apply Nat.lt_of_not_ge
  intro small
  have step : 10^(u*t) ≤ 7^(v*t) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left cmp _
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) small)
    (Nat.le_trans step (Nat.pow_le_pow_right (by decide) large))) fits

-- Indices increase from the units end (right or bottom). A blank is none.
-- These are only the properties of decimal lines needed below. Each nonzero
-- digit occurs, every filled cell refers to an actual place (no leading
-- padding), and all less significant places occur at smaller indices.
structure Line {w : Nat} (f : Fin w → Option Nat) where
  exp : Nat
  fits : 7^exp < 10^w
  occurs : ∀ k, digit (7^exp) k ≠ 0 → ∃ i, f i = some (digit (7^exp) k)
  actual : ∀ i d, f i = some d → ∃ k, 10^k ≤ 7^exp ∧ d = digit (7^exp) k ∧
    ∀ l, l < k → ∃ j, j.val < i.val ∧ f j = some (digit (7^exp) l)

theorem nontrivial {w} {f : Fin w → Option Nat} (r : Line f)
    (i : Fin w) (d : Nat) (cell : f i = some d) (hd : bad d) : 2 ≤ r.exp := by
  obtain ⟨k,hk,e,_⟩ := r.actual i d cell
  apply Nat.le_of_not_gt
  intro h
  have small : 7^r.exp ≤ 7^1 := Nat.pow_le_pow_right (by decide) (by omega)
  have z : k=0 := by
    by_cases hz : k=0
    · exact hz
    have := Nat.pow_le_pow_right (n:=10) (by decide) (show 1 ≤ k by omega)
    omega
  subst k
  rcases show r.exp=0 ∨ r.exp=1 by omega with a|a <;>
    rw [a] at e <;> unfold bad at hd <;> simp [digit] at e <;> omega

theorem width {h w : Nat} (g : Fin h → Fin w → Option Nat)
    (rows : ∀ i, Line (g i)) (cols : ∀ j, Line (fun i => g i j))
    (i : Fin h) (j : Fin w) (d : Nat) (cell : g i j = some d) (hd : bad d) :
    minimum ≤ w := by
  suffices aux : ∀ m : Nat, ∀ u : Fin h, u.val = m → ∀ v e, g u v = some e →
      bad e → minimum ≤ w from aux i.val i rfl j d cell hd
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hu v e ce he
    have lo := nontrivial (rows u) v e ce he
    by_cases hi : (rows u).exp ≤ 10^12
    · obtain ⟨k,_,no⟩ := forbidden _ lo hi
      obtain ⟨c,hc⟩ := (rows u).occurs k (fun z => no (Or.inl z))
      obtain ⟨p,_,eq,below⟩ := (cols c).actual u _ hc
      rw [eq] at no
      apply Classical.byContradiction
      intro narrow
      apply no
      apply terminal
      intro l hl badL
      obtain ⟨b,hb,cb⟩ := below l hl
      exact narrow (ih b.val (by omega) b rfl c _ cb badL)
    · exact scale 422549 500000 2000000 _ _ comparison (by omega) (rows u).fits

theorem dimensions {h w : Nat} (g : Fin h → Fin w → Option Nat)
    (rows : ∀ i, Line (g i)) (cols : ∀ j, Line (fun i => g i j))
    (i : Fin h) (j : Fin w) (d : Nat) (cell : g i j = some d) (hd : bad d) :
    845098000001 ≤ h ∧ 845098000001 ≤ w :=
  ⟨width (fun j i => g i j) cols rows j i d cell hd, width g rows cols i j d cell hd⟩

#print axioms forbidden
#print axioms dimensions
end Trillion
