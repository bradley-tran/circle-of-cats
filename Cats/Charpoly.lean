import Cats.Talks
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Module

/-!
# The characteristic polynomial of a step

The first accepted solution relies on `det (λ I - M) = λ P_n(λ)`, where `M` is the matrix of one
step and `P_n` is given by a Fibonacci-like recurrence. The article derives the eigenvalues,
but not their multiplicities, and checks the determinant numerically for `n ≤ 40`. Here it is
proved for every `n ≥ 2` (`charpoly_stepMatrix`).

The proof. A closed state is a window of `d = n - 1` colors, on which one *talk* acts by a
companion matrix `C` with characteristic polynomial `p(x) = x^d + x^(d-1) + 1`, and one step is
`C ^ n`. Since `C^d + C^(d-1) = -1`,

  `(λ - C^n) (C + 1) = C² + λ C + λ = (x₁ - C) (x₂ - C)`,

where `x₁ + x₂ = -λ` and `x₁ x₂ = λ`. Taking determinants, `det (λ - C^n) = ± p(x₁) p(x₂)`, and
expanding that product gives `P_n(λ)`.
-/

namespace Cats

open Polynomial Finset

/-! ### The polynomials -/

/-- The Fibonacci-like polynomials `F_(k+2) = -λ (F_(k+1) + F_k)`. -/
noncomputable def F : ℕ → (ZMod 3)[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => -X * (F (k + 1) + F k)

/-- `P_n = (-1)^(n-1) (F_n + 2 F_(n-1) + λ^(n-2) + 1)`. -/
noncomputable def P (n : ℕ) : (ZMod 3)[X] :=
  (-1) ^ (n - 1) * (F n + 2 * F (n - 1) + X ^ (n - 2) + 1)

/-- Cassini's identity. -/
theorem cassini (k : ℕ) : F (k + 2) * F k - F (k + 1) ^ 2 = -X ^ k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have h1 : F (k + 3) = -X * (F (k + 2) + F (k + 1)) := rfl
    have h2 : F (k + 2) = -X * (F (k + 1) + F k) := rfl
    rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, h1]
    linear_combination X * ih - F (k + 2) * h2

/-- The closed form of `F`. -/
theorem coeff_F (k j : ℕ) :
    (F (k + 1)).coeff j = if j ≤ k then (-1) ^ j * (j.choose (k - j) : ZMod 3) else 0 := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => rcases j with _ | j <;> simp [F, coeff_one]
  | one => rcases j with _ | _ | j <;> simp [F, coeff_X]
  | more k ih0 ih1 =>
    have h : F (k + 2 + 1) = -(X * (F (k + 1 + 1) + F (k + 1))) := by rw [F, neg_mul]
    rw [h, coeff_neg]
    rcases j with _ | j
    · simp
    rw [coeff_X_mul, coeff_add, ih0, ih1]
    rcases Nat.lt_trichotomy j (k + 1) with hj | rfl | hj
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        show k + 1 - j = k - j + 1 by omega, show k + 2 - (j + 1) = k - j + 1 by omega,
        Nat.choose_succ_succ]
      push_cast
      ring
    · simp [pow_succ]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

/-- `binom_mod3` from `solution-cassini.cpp`. -/
def binomMod3 (n k : ℕ) : ℕ :=
  if n = 0 ∧ k = 0 then 1
  else if n % 3 < k % 3 then 0
  else (if n % 3 = 2 ∧ k % 3 = 1 then 2 else 1) * binomMod3 (n / 3) (k / 3) % 3
termination_by n + k
decreasing_by omega

theorem binomMod3_eq (n k : ℕ) : binomMod3 n k = n.choose k % 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction n, k using binomMod3.induct with
  | case1 n k h => obtain ⟨rfl, rfl⟩ := h; simp [binomMod3]
  | case2 n k h h' =>
    have hl : n.choose k % 3 = _ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
    rw [binomMod3, ite_eq_right h, ite_eq_left h', hl, Nat.choose_eq_zero_of_lt h']
    simp
  | case3 n k h h' ih =>
    have hl : n.choose k % 3 = _ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
    have hd : (n % 3).choose (k % 3) = if n % 3 = 2 ∧ k % 3 = 1 then 2 else 1 := by
      have := Nat.mod_lt n (show 0 < 3 by omega)
      generalize n % 3 = a at *
      generalize k % 3 = b at *
      interval_cases a <;> interval_cases b <;> simp_all
    rw [binomMod3, ite_eq_right h, ite_eq_right h', ih, hl, hd, Nat.mul_mod_mod]

section Roots

variable {A : Type*} [CommRing A] [Algebra (ZMod 3) A] {l x y : A}

theorem lucas_eq (h1 : x + y = -l) (h2 : x * y = l) (k : ℕ) :
    x ^ (k + 1) + y ^ (k + 1) + x ^ k + y ^ k = aeval l (F (k + 2)) + 2 * aeval l (F (k + 1)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [F]; linear_combination h1
  | one => simp [F]; linear_combination (x + y - l + 1) * h1 - 2 * h2
  | more k ih0 ih1 =>
    have e1 : aeval l (F (k + 4)) = -l * (aeval l (F (k + 3)) + aeval l (F (k + 2))) := by
      rw [F]; simp
    have e2 : aeval l (F (k + 3)) = -l * (aeval l (F (k + 2)) + aeval l (F (k + 1))) := by
      rw [F]; simp
    replace ih1 : x ^ (k + 2) + y ^ (k + 2) + x ^ (k + 1) + y ^ (k + 1) =
      aeval l (F (k + 3)) + 2 * aeval l (F (k + 2)) := ih1
    change x ^ (k + 3) + y ^ (k + 3) + x ^ (k + 2) + y ^ (k + 2) =
      aeval l (F (k + 4)) + 2 * aeval l (F (k + 3))
    have r : ∀ z : A, z ^ 2 + l * z + l = 0 → ∀ m, z ^ (m + 2) = -l * (z ^ (m + 1) + z ^ m) := by
      intro z hz m
      linear_combination z ^ m * hz
    have hx := r x (by linear_combination x * h1 - h2)
    have hy := r y (by linear_combination y * h1 - h2)
    have hx0 := hx k
    have hy0 := hy k
    have hx1 := hx (k + 1)
    have hy1 := hy (k + 1)
    linear_combination hx0 + hy0 + hx1 + hy1 - l * ih0 - l * ih1 - e1 - 2 * e2

/-- `P_n(λ) = ± p(x₁) p(x₂)`. -/
theorem aeval_P (h1 : x + y = -l) (h2 : x * y = l) (e : ℕ) :
    aeval l (P (e + 2)) =
      (-1) ^ (e + 1) * ((x ^ (e + 1) + x ^ e + 1) * (y ^ (e + 1) + y ^ e + 1)) := by
  have hl := lucas_eq h1 h2 e
  have hp : x ^ e * y ^ e = l ^ e := by rw [← mul_pow, h2]
  simp only [P, map_mul, map_pow, map_neg, map_one, map_add, aeval_X, map_ofNat,
    show e + 2 - 1 = e + 1 from rfl, show e + 2 - 2 = e from rfl]
  congr 1
  linear_combination -hl - (x * y + x + y + 1) * hp - l ^ e * h1 - l ^ e * h2

/-- `P_n` vanishes at a step, in any ring where `x`, a talk, is a root of `x^d + x^(d-1) + 1`. The
article checks this for `n ≤ 59`. -/
theorem aeval_P_step (e : ℕ) (hx : x ^ (e + 1) + x ^ e + 1 = 0) :
    aeval (x ^ (e + 2)) (P (e + 2)) = 0 := by
  rw [aeval_P (x := x) (y := x ^ (e + 1)) (by linear_combination x * hx) (by ring), hx]
  simp

end Roots

/-! ### One talk as a companion matrix -/

section Companion

variable {K : Type*} [CommRing K] {e : ℕ}

/-- Continue a window of `d = e + 1` values by the recurrence `s_m = -(s_(m-1) + s_(m-d))`. -/
def extend (w : Fin (e + 1) → K) (m : ℕ) : K :=
  if h : m < e + 1 then w ⟨m, h⟩ else -(extend w (m - 1) + extend w (m - (e + 1)))
termination_by m
decreasing_by all_goals omega

theorem extend_of_lt (w : Fin (e + 1) → K) {m : ℕ} (h : m < e + 1) : extend w m = w ⟨m, h⟩ := by
  rw [extend, dite_eq_left h]

theorem extend_add (w : Fin (e + 1) → K) (m : ℕ) :
    extend w (e + 1 + m) = -(extend w (e + m) + extend w m) := by
  rw [extend, dite_eq_right (by omega), show e + 1 + m - 1 = e + m by omega, Nat.add_sub_cancel_left]

/-- Move the window one talk ahead. -/
def slide : (Fin (e + 1) → K) →ₗ[K] (Fin (e + 1) → K) where
  toFun w i := if h : i.val + 1 < e + 1 then w ⟨i.val + 1, h⟩ else -(w (Fin.last e) + w 0)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · ring
  map_smul' c w := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rfl
    · ring

theorem slide_apply (w : Fin (e + 1) → K) (i : Fin (e + 1)) :
    slide w i = extend w (i.val + 1) := by
  change (if h : i.val + 1 < e + 1 then w ⟨i.val + 1, h⟩ else -(w (Fin.last e) + w 0)) = _
  split
  · next h => rw [extend_of_lt w h]
  · next h =>
    have hi : i.val + 1 = e + 1 + 0 := by omega
    rw [hi, extend_add, extend_of_lt w (by omega : e + 0 < e + 1), extend_of_lt w (Nat.succ_pos e)]
    rfl

theorem extend_slide (w : Fin (e + 1) → K) (m : ℕ) : extend (slide w) m = extend w (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m (e + 1) with h | h
    · rw [extend_of_lt _ h, slide_apply]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [extend_add, ih _ (by omega), ih _ (by omega), Nat.add_assoc (e + 1), extend_add,
        Nat.add_assoc]

variable (K e) in
/-- The matrix of one talk. -/
def talkMatrix : Matrix (Fin (e + 1)) (Fin (e + 1)) K := LinearMap.toMatrix' slide

theorem talkMatrix_pow_mulVec (q : ℕ) (w : Fin (e + 1) → K) (i : Fin (e + 1)) :
    (talkMatrix K e ^ q).mulVec w i = extend w (q + i.val) := by
  induction q generalizing w with
  | zero => simp [extend_of_lt w i.isLt]
  | succ q ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, talkMatrix, LinearMap.toMatrix'_mulVec, ← talkMatrix, ih,
      extend_slide]
    congr 1; omega

theorem charpoly_talkMatrix [Nontrivial K] :
    (talkMatrix K e).charpoly = X ^ (e + 1) + X ^ e + 1 := by
  set p : K[X] := X ^ (e + 1) + X ^ e + 1 with hp
  have hpC : aeval (talkMatrix K e) p = 0 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun w => funext fun i => ?_
    change (aeval (talkMatrix K e) p).mulVec w i = (0 : Matrix _ _ K).mulVec w i
    simp only [hp, map_add, map_pow, aeval_X, map_one, Matrix.add_mulVec, Pi.add_apply,
      talkMatrix_pow_mulVec, Matrix.one_mulVec, extend_add, Matrix.zero_mulVec, Pi.zero_apply]
    rw [extend_of_lt w i.isLt]
    ring
  have hlt : (X ^ e + 1 : K[X]).degree < ((e + 1 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (b := ((e : ℕ) : WithBot ℕ)) (by compute_degree; exact le_rfl) ?_
    exact_mod_cast Nat.lt_succ_self e
  have hpm : p.Monic := by rw [hp, add_assoc]; exact monic_X_pow_add hlt
  have hpd : p.degree = ((e + 1 : ℕ) : WithBot ℕ) := by
    rw [hp, add_assoc, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hcd : (talkMatrix K e).charpoly.degree = ((e + 1 : ℕ) : WithBot ℕ) := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
  set q := (talkMatrix K e).charpoly - p with hq
  have hqd : q.degree < ((e + 1 : ℕ) : WithBot ℕ) := by
    rw [← hcd]
    refine degree_sub_lt_left (hcd.trans hpd.symm) (Matrix.charpoly_monic _).ne_zero ?_
    rw [(Matrix.charpoly_monic _).leadingCoeff, hpm.leadingCoeff]
  have hq0 : aeval (talkMatrix K e) q = 0 := by
    rw [hq, map_sub, Matrix.aeval_self_charpoly, hpC, sub_zero]
  have hqn : q.natDegree < e + 1 := by
    rcases eq_or_ne q 0 with h | h
    · rw [h, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h).2 hqd
  have : q = 0 := by
    ext i
    rcases Nat.lt_or_ge i (e + 1) with hi | hi
    · have h := congrFun (congrArg (fun M => M.mulVec (Pi.single ⟨i, hi⟩ (1 : K))) hq0) 0
      rw [aeval_eq_sum_range' hqn] at h
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
        talkMatrix_pow_mulVec, Matrix.zero_mulVec, Pi.zero_apply, smul_eq_mul, Fin.val_zero,
        Nat.add_zero] at h
      rw [sum_eq_single_of_mem i (mem_range.2 hi)] at h
      · simpa [extend_of_lt _ hi] using h
      · intro j hj hji
        rw [extend_of_lt _ (mem_range.1 hj), Pi.single_eq_of_ne (by simpa [Fin.ext_iff] using hji),
          mul_zero]
    · rw [coeff_zero]
      exact coeff_eq_zero_of_degree_lt (hqd.trans_le (by exact_mod_cast hi))
  exact sub_eq_zero.1 this

/-- The heart of the proof: `(λ - C^n) (C + 1) = (x₁ - C) (x₂ - C)`, in determinants. -/
theorem det_sub_pow {c : Matrix (Fin (e + 1)) (Fin (e + 1)) K}
    (hc : c.charpoly = X ^ (e + 1) + X ^ e + 1) {l x y : K} (h1 : x + y = -l) (h2 : x * y = l) :
    (Matrix.scalar _ l - c ^ (e + 2)).det =
      (-1) ^ (e + 1) * ((x ^ (e + 1) + x ^ e + 1) * (y ^ (e + 1) + y ^ e + 1)) := by
  have hs : ∀ z : K, Matrix.scalar (Fin (e + 1)) z = z • 1 := fun z => by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hdet : ∀ z : K, (z • 1 - c).det = z ^ (e + 1) + z ^ e + 1 := by
    intro z
    rw [← hs, ← Matrix.eval_charpoly, hc]
    simp
  have hrel : c ^ (e + 1) + c ^ e + 1 = 0 := by
    have := Matrix.aeval_self_charpoly c
    simpa [hc] using this
  have hmul : (l • 1 - c ^ (e + 2)) * (c + 1) = (x • 1 - c) * (y • 1 - c) := by
    have e1 : c ^ (e + 2) * (c + 1) = -(c * c) := by
      have : c ^ (e + 2) * (c + 1) = c * c * (c ^ (e + 1) + c ^ e + 1) - c * c := by
        simp only [pow_succ', mul_add, mul_one, mul_assoc, add_sub_cancel_right]
        rw [← pow_succ, pow_succ']
      rw [this, hrel, mul_zero, zero_sub]
    have e2 : (x • 1 - c) * (y • 1 - c) = (x * y) • 1 - (x + y) • c + c * c := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [sub_mul, e1, e2, h1, h2, smul_mul_assoc, one_mul, smul_add, neg_smul]
    abel
  have hc1 : (c + 1).det = (-1) ^ (e + 1) := by
    have : c + 1 = -((-1 : K) • 1 - c) := by rw [neg_smul, one_smul]; abel
    rw [this, Matrix.det_neg, hdet, Fintype.card_fin, pow_succ (-1 : K) e]
    ring
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hdet, hdet, hc1] at this
  have hsq : ((-1 : K) ^ (e + 1)) * (-1) ^ (e + 1) = 1 := by rw [← mul_pow]; simp
  rw [hs]
  linear_combination (-1) ^ (e + 1) * this - (l • 1 - c ^ (e + 2)).det * hsq

end Companion

/-- The characteristic polynomial of `n` talks. -/
theorem charpoly_talkMatrix_pow (e : ℕ) :
    (talkMatrix (ZMod 3) e ^ (e + 2)).charpoly = P (e + 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f := algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))
  apply Polynomial.map_injective f f.injective
  refine Polynomial.funext fun l => ?_
  obtain ⟨x, hx⟩ : ∃ x, x ^ 2 + l * x + l = 0 := by
    have hd : (X ^ 2 + C l * X + C l).degree ≠ 0 := by
      rw [show (X ^ 2 + C l * X + C l) = C 1 * X ^ 2 + C l * X + C l by simp,
        degree_quadratic one_ne_zero]
      decide
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨x, by simpa [IsRoot] using hx⟩
  have h1 : x + (-l - x) = -l := by ring
  have h2 : x * (-l - x) = l := by linear_combination -hx
  have hc : ((talkMatrix (ZMod 3) e).map f).charpoly = X ^ (e + 1) + X ^ e + 1 := by
    rw [Matrix.charpoly_map, charpoly_talkMatrix]
    simp
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.map_pow, det_sub_pow hc h1 h2,
    ← aeval_P h1 h2, eval_map_algebraMap]

/-! ### The matrix of a step -/

section Step

variable {n : ℕ}

theorem step_add (v w : Fin n → ZMod 3) : step mixZ (v + w) = step mixZ v + step mixZ w := by
  let m (a b : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (mixZ a.1 b.1, mixZ a.2 b.2)
  let u : Fin n → ZMod 3 × ZMod 3 := fun i => (v i, w i)
  have h := comp_step (mix := m) (mix' := mixZ) (f := fun a => a.1 + a.2)
    (fun a b => by simp only [m, mixZ]; ring) u
  have h1 := comp_step (mix := m) (mix' := mixZ) (f := Prod.fst) (fun _ _ => rfl) u
  have h2 := comp_step (mix := m) (mix' := mixZ) (f := Prod.snd) (fun _ _ => rfl) u
  change _ = step mixZ (Prod.fst ∘ u) + step mixZ (Prod.snd ∘ u)
  rw [← h1, ← h2]
  exact h.symm

theorem step_smul (c : ZMod 3) (v : Fin n → ZMod 3) : step mixZ (c • v) = c • step mixZ v :=
  (comp_step (mix := mixZ) (mix' := mixZ) (f := fun a => c * a)
    (fun a b => by simp only [mixZ]; ring) v).symm

/-- One step, as a linear map. -/
def stepLin (n : ℕ) : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) where
  toFun := step mixZ
  map_add' := step_add
  map_smul' := step_smul

/-- The matrix `M` of one step. -/
def stepMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 3) := LinearMap.toMatrix' (stepLin n)

theorem stepMatrix_mulVec (v : Fin n → ZMod 3) : (stepMatrix n).mulVec v = step mixZ v := by
  rw [stepMatrix, LinearMap.toMatrix'_mulVec]; rfl

theorem stepMatrix_pow_mulVec (k : ℕ) (v : Fin n → ZMod 3) :
    (stepMatrix n ^ k).mulVec v = (step mixZ)^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepMatrix_mulVec, Function.iterate_succ_apply']

/-- A window of `d` colors as a state of `d + 1` cats: cat 0 copies the last cat. -/
def close (e : ℕ) : (Fin (e + 1) → ZMod 3) →ₗ[ZMod 3] (Fin (e + 2) → ZMod 3) where
  toFun u := Fin.cons (u (Fin.last e)) u
  map_add' u v := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c u := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- Forget cat 0. -/
def tail (e : ℕ) : (Fin (e + 2) → ZMod 3) →ₗ[ZMod 3] (Fin (e + 1) → ZMod 3) :=
  LinearMap.funLeft (ZMod 3) (ZMod 3) Fin.succ

theorem succ_eq_cat {e : ℕ} (i : Fin (e + 1)) : i.succ = cat (e + 1) (i.val + 1) := by
  ext; simp [cat, Nat.mod_eq_of_lt (show i.val + 1 < e + 1 + 1 by omega)]

theorem step_eq_close_tail (e : ℕ) :
    stepLin (e + 2) = close e ∘ₗ (tail e ∘ₗ stepLin (e + 2)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  refine Fin.cases ?_ (fun i => rfl) i
  change step mixZ v 0 = step mixZ v (Fin.last e).succ
  rw [succ_eq_cat]
  exact (iterate_step_zero (mix := mixZ) (s := v) 0).trans
    (iterate_step_cat (mix := mixZ) (s := v) 0 (e + 1) (by omega) le_rfl).symm

theorem close_cat {e : ℕ} (u : Fin (e + 1) → ZMod 3) {p : ℕ} (hp : p < e + 1) :
    close e u (cat (e + 1) (p + 1)) = extend u p := by
  rw [extend_of_lt u hp, ← succ_eq_cat ⟨p, hp⟩]
  rfl

theorem out_close {e : ℕ} (u : Fin (e + 1) → ZMod 3) (p : ℕ) :
    out mixZ (close e u) p = extend u (e + 1 + p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases p with _ | p
    · rw [out_zero, extend_add, extend_of_lt u (by omega : e + 0 < e + 1),
        close_cat (p := 0) u (by omega)]
      rfl
    · rw [out_succ (by omega), ih p (by omega), extend_add u (p + 1),
        show e + 1 + p = e + (p + 1) by omega]
      rw [mixZ]
      congr 2
      split
      · next h => exact close_cat u h
      · next h => rw [ih _ (by omega)]; congr 1; omega

theorem tail_step_close (e : ℕ) (u : Fin (e + 1) → ZMod 3) :
    tail e (stepLin (e + 2) (close e u)) = (talkMatrix (ZMod 3) e ^ (e + 2)).mulVec u := by
  funext i
  rw [talkMatrix_pow_mulVec]
  change step mixZ (close e u) i.succ = _
  rw [succ_eq_cat]
  refine (iterate_step_cat (mix := mixZ) (s := close e u) 0 (i.val + 1) (by omega)
    (by omega)).trans ?_
  rw [out_close]
  congr 1; omega

/-- **The characteristic polynomial of a step**: `det (λ I - M) = λ P_n(λ)`. -/
theorem charpoly_stepMatrix (e : ℕ) : (stepMatrix (e + 2)).charpoly = X * P (e + 2) := by
  have h : LinearMap.toMatrix' (tail e ∘ₗ stepLin (e + 2)) * LinearMap.toMatrix' (close e) =
      talkMatrix (ZMod 3) e ^ (e + 2) := by
    rw [← LinearMap.toMatrix'_comp]
    apply Matrix.mulVec_injective
    funext u
    rw [LinearMap.toMatrix'_mulVec]
    exact tail_step_close e u
  rw [stepMatrix, step_eq_close_tail, LinearMap.toMatrix'_comp,
    Matrix.charpoly_mul_comm_of_le _ _ (by simp), h, charpoly_talkMatrix_pow]
  simp

/-- `P_n` annihilates every state that has already taken one step. -/
theorem aeval_P_mul_stepMatrix (e : ℕ) :
    aeval (stepMatrix (e + 2)) (P (e + 2)) * stepMatrix (e + 2) = 0 := by
  have := Matrix.aeval_self_charpoly (stepMatrix (e + 2))
  rwa [charpoly_stepMatrix, mul_comm, map_mul, aeval_X] at this

/-- **Correctness of the first accepted solution**: with `r = x^k mod P_n`, the state after
`k + 1` steps is `r(M)` applied to the state after one step. -/
theorem cassini_solution (e k : ℕ) (r : (ZMod 3)[X]) (hr : P (e + 2) ∣ X ^ k - r)
    (v : Fin (e + 2) → ZMod 3) :
    (step mixZ)^[k + 1] v = (aeval (stepMatrix (e + 2)) r).mulVec (step mixZ v) := by
  obtain ⟨q, hq⟩ := hr
  have h : (aeval (stepMatrix (e + 2)) (X ^ k - r)) * stepMatrix (e + 2) = 0 := by
    rw [hq, mul_comm, map_mul, mul_assoc, aeval_P_mul_stepMatrix, mul_zero]
  rw [map_sub, map_pow, aeval_X, sub_mul, sub_eq_zero, ← pow_succ] at h
  rw [← stepMatrix_pow_mulVec, h, ← Matrix.mulVec_mulVec, stepMatrix_mulVec]

end Step

end Cats
