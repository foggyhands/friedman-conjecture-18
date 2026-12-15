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

def clean : Nat → Nat → Bool
  | 0, _ => true
  | m+1, x => (x%10 == 0 || x%10 == 1 || x%10 == 3 || x%10 == 7 || x%10 == 9) && clean m (x/10)

def scan : Nat → Nat → Bool
  | 0, x => !clean 17 x
  | m+1, x => scan m x && scan m ((x * (7^(2^m) % 10^17)) % 10^17)

set_option exponentiation.threshold 10000
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem checked : scan 14 49 = true := by decide

theorem clean_of_digits (m x : Nat) (h : ∀ i, allowed (digit x i)) :
    clean m (x % 10^m) = true := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have u := h 0
    simp only [digit,Nat.pow_zero,Nat.div_one,allowed] at u
    rw [clean,Nat.pow_succ,Nat.mod_mul_left_div_self,
      Nat.mod_mod_of_dvd x (by exact Nat.dvd_mul_left 10 (10^m))]
    have v : ∀ i, allowed (digit (x/10) i) := by
      intro i
      unfold digit
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.pow_succ]
      exact h (i+1)
    rw [ih _ v]
    rcases u with e|e|e|e|e <;> simp [e]

theorem scan_ok (m a i : Nat) (hi : i < 2^m) (hs : scan m (7^a%10^17) = true) :
    clean 17 (7^(a+i)%10^17) = false := by
  induction m generalizing a i with
  | zero =>
    have : i=0 := by omega
    subst i
    simpa [scan] using hs
  | succ m ih =>
    rw [scan,Bool.and_eq_true,← Nat.mul_mod,← Nat.pow_add] at hs
    by_cases h : i < 2^m
    · exact ih a i h hs.1
    rw [Nat.pow_succ] at hi
    have v := ih (a+2^m) (i-2^m) (by omega) hs.2
    rw [show a+2^m+(i-2^m)=a+i by omega] at v
    exact v

-- For each row digit, give its column exponent and place, counting
-- from the bottom and skipping blanks. Padding on the left uses 0.
theorem bottomRow (a : Nat) (ha : 2 ≤ a)
    (columns : ∀ j, digit (7^a) j ≠ 0 → ∃ n k, digit (7^a) j = digit (7^n) k ∧
      ∀ i, i < k → ¬bad (digit (7^n) i)) : 16386 ≤ a := by
  have h : ∀ j, allowed (digit (7^a) j) := by
    intro j
    by_cases z : digit (7^a) j = 0
    · exact Or.inl z
    obtain ⟨n,k,e,l⟩ := columns j z
    rw [e]
    exact terminal n k l
  apply Nat.le_of_not_gt
  intro small
  have f := scan_ok 14 2 (a-2) (by omega) checked
  rw [show 2+(a-2)=a by omega, clean_of_digits 17 _ h] at f
  contradiction

#print axioms bottomRow
