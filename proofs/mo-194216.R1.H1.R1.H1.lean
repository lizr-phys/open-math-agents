import OMAReductions.R_mo_194216_R1_H1_R1

/-!
The progression `49, 97, ..., 199969` contains every prime below 200000
that is one modulo 48. For each entry, the kernel checks a proper divisor
or a triple `(b,u,e)` with `e*(2*b*u-e)` dividing `p+b`.
-/

namespace SquareFactorOneMod48

def divisors : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 41, 103, 31, 71, 97, 107, 137, 167, 251, 401,
   43, 47, 73, 79, 89, 113, 127, 151, 191, 193, 199, 223, 233, 239, 241,
   257, 263, 271, 281, 311, 313, 337, 353, 359, 367, 383, 409, 431, 433, 439]

def triples : List (ℕ × ℕ × ℕ) :=
  [(3,1,1), (7,1,4), (11,1,1), (15,1,2), (23,1,4), (3,2,1), (23,1,2),
   (15,1,8), (7,1,1), (15,1,4), (31,1,22), (71,1,10), (7,5,2), (23,1,12),
   (23,5,2), (3,3,1), (7,3,4), (11,1,3), (39,1,2), (3,5,1), (71,1,4),
   (47,1,2), (3,4,1), (119,1,10), (11,4,1), (35,1,1), (31,3,2), (39,1,10),
   (59,1,3), (15,5,2), (39,3,4), (63,1,4), (11,2,3), (31,1,4), (87,1,2),
   (111,3,1), (3,8,1), (23,3,1), (27,5,1), (31,1,10), (39,1,4), (59,1,5),
   (63,1,2), (167,1,12), (3,10,1), (7,3,1), (7,7,1), (11,22,13), (11,28,9),
   (19,3,49), (59,12,1)]

def properDivisor (p q : ℕ) : Bool := decide (1 < q ∧ q < p ∧ q ∣ p)

def validTriple (p : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b, u, e) := t
  decide (b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2*b*u ∧ e*(2*b*u-e) ∣ p+b)

def covered (p : ℕ) : Bool :=
  divisors.any (properDivisor p) || triples.any (validTriple p)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2400000 in
theorem coverage : (List.range 4166).all (fun k => covered (48*k+49)) = true := by
  decide +kernel

end SquareFactorOneMod48

open SquareFactorOneMod48

theorem OMA.solution : OMA.R_mo_194216_R1_H1_R1.H1 := by
  intro p hp hr hlt
  have hlo := hp.two_le
  have hdiv := Nat.mod_add_div p 48
  have hk : p/48-1 ∈ List.range 4166 := List.mem_range.mpr (by omega)
  have heq : 48*(p/48-1)+49 = p := by omega
  have h := List.all_eq_true.mp coverage _ hk
  change covered (48*(p/48-1)+49) = true at h
  rw [heq] at h
  unfold covered at h
  rw [Bool.or_eq_true] at h
  rcases h with hc | hw
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hc
    have hq' : 1 < q ∧ q < p ∧ q ∣ p := of_decide_eq_true hq
    rcases hp.eq_one_or_self_of_dvd q hq'.2.2 with h1 | hself <;> omega
  · obtain ⟨⟨b,u,e⟩, _, ht⟩ := List.any_eq_true.mp hw
    exact ⟨b, u, e, of_decide_eq_true ht⟩
