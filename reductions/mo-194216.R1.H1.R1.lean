import OMAReductions.R_mo_194216_R1

/-!
For the residual class `p ≡ 1 mod 48`, a divisor of the form `4*k*u-1` of `p+4*k`
provides a square witness with no size bound on `p`. The cofactor supplies `b`.
The finite step asks for a certificate for every prime in the progression. The
unbounded step only needs to treat primes avoiding the full family with gap two.
-/

namespace OMA.R_mo_194216_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 48 = 1 → p < 200000 →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2*b*u ∧ e*(2*b*u-e) ∣ p+b

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 48 = 1 → 200000 ≤ p →
    (∀ q : ℕ, q ∣ (p+3)/4 → q % 3 ≠ 2) →
    (∀ d : ℕ, d ∣ p+1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2*b*u-1) ∣ p+b) →
    (∀ k u : ℕ, 0 < k → 0 < u → ¬ (4*k*u-1) ∣ p+4*k) →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 3 ≤ e ∧ e < 2*b*u ∧ e*(2*b*u-e) ∣ p+b

/-- A divisor certificate yields the root `k*u*(u*b-e)`, where `k` is the cofactor. -/
lemma squareOfFactor (p b u e : ℕ) (hb : b % 4 = 3) (hu : 0 < u)
    (he : e < 2*b*u) (hd : e*(2*b*u-e) ∣ p+b) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ)^2 * (b : ℤ)^2 - (a : ℤ)*b - (a : ℤ)*p) := by
  obtain ⟨k, hk⟩ := hd
  have hbpos : 0 < b := by omega
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  have hi := congrArg (fun n : ℕ => (n : ℤ)) hk
  change ((p+b : ℕ) : ℤ) = ((e*(2*b*u-e)*k : ℕ) : ℤ) at hi
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt he)] at hi
  change (p : ℤ) + b = (e : ℤ)*(2*(b : ℤ)*u-e)*k at hi
  have hp : (p : ℤ) = (e : ℤ)*(2*(b : ℤ)*u-e)*k-b := by omega
  refine ⟨k*(u*u), b, Nat.mul_pos hkpos (Nat.mul_pos hu hu), hbpos, hb,
    (k : ℤ)*u*((u : ℤ)*b-e), ?_⟩
  push_cast
  rw [hp]
  ring

/-- An arithmetic progression of divisors of `p+4*k` gives the entire gap-two family. -/
lemma squareOfDivisor (p k u : ℕ) (h4 : p % 4 = 1) (hk : 0 < k) (hu : 0 < u)
    (hd : (4*k*u-1) ∣ p+4*k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ)^2 * (b : ℤ)^2 - (a : ℤ)*b - (a : ℤ)*p) := by
  obtain ⟨b, h⟩ := hd
  have hku : 0 < k*u := Nat.mul_pos hk hu
  have hpos : 1 ≤ 4*k*u := by rw [Nat.mul_assoc]; omega
  have hmod : (4*k*u-1) % 4 = 3 := by rw [Nat.mul_assoc]; omega
  have hres := congrArg (fun n : ℕ => n % 4) h
  change (p+4*k) % 4 = ((4*k*u-1)*b) % 4 at hres
  rw [Nat.add_mul_mod_self_left, h4, Nat.mul_mod, hmod] at hres
  have hb : b % 4 = 3 := by omega
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  change ((p+4*k : ℕ) : ℤ) = (((4*k*u-1)*b : ℕ) : ℤ) at hi
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub hpos] at hi
  change (p : ℤ)+4*k = (4*(k : ℤ)*u-1)*b at hi
  have hp : (p : ℤ) = (4*(k : ℤ)*u-1)*b-4*k := by omega
  refine ⟨k*(u*u), b, Nat.mul_pos hk (Nat.mul_pos hu hu), by omega, hb,
    (k : ℤ)*u*((u : ℤ)*b-2), ?_⟩
  push_cast
  rw [hp]
  ring

theorem main : H1 → H2 → OMA.R_mo_194216_R1.H1 := by
  intro small large p hp h48 hq hd hprev
  by_cases hs : p < 200000
  · obtain ⟨b, u, e, hb, hu, _, he, hdiv⟩ := small p hp h48 hs
    exact squareOfFactor p b u e hb hu he hdiv
  by_cases hpair : ∃ k u : ℕ, 0 < k ∧ 0 < u ∧ (4*k*u-1) ∣ p+4*k
  · obtain ⟨k,u,hk,hu,hdiv⟩ := hpair
    have h4 : p % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (show 4 ∣ 48 by decide), h48]
    exact squareOfDivisor p k u h4 hk hu hdiv
  · have none : ∀ k u : ℕ, 0 < k → 0 < u → ¬ (4*k*u-1) ∣ p+4*k :=
      fun k u hk hu hdiv => hpair ⟨k,u,hk,hu,hdiv⟩
    obtain ⟨b, u, e, hb, hu, _, he, hdiv⟩ := large p hp h48 (by omega) hq hd hprev none
    exact squareOfFactor p b u e hb hu he hdiv

end OMA.R_mo_194216_R1_H1_R1
