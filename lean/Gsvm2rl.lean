import Init

namespace Gsvm2rl

/-!
  Machine-checked exact rational soundness of the gsvm2rl ramp-loss l1-SVM
  dual certification framework (pure Init, zero external libraries):
    1. Exact rational arithmetic (Q) with positive integer denominator.
    2. 1-fold l1-gradient aggregation and big-M-free min(1, M * lambda_i) strengthening.
    3. Exact completeness of all four binary partition disjunctions (var, set0, set1, setk).
    4. Explicit kappa-scaling and nonnegative cut/branch-row aggregation deriving leaf weak duality.
    5. End-to-end certificate-tree soundness linked to complete binary partition tree induction.
    6. Concrete 1-split branching tree witness (with kappa > 1 scaling) and negative junkModel refutation.
-/

structure Q where
  n : Int
  d : Int
  hd : 0 < d

def Q.zero : Q := Q.mk 0 1 (by omega)
def Q.one : Q := Q.mk 1 1 (by omega)
def Q.two : Q := Q.mk 2 1 (by omega)
def Q.ofInt (k : Int) : Q := Q.mk k 1 (by omega)

def Q.le (a b : Q) : Prop := a.n * b.d ≤ b.n * a.d
def Q.eqv (a b : Q) : Prop := a.n * b.d = b.n * a.d

def Q.add (a b : Q) : Q :=
  Q.mk (a.n * b.d + b.n * a.d) (a.d * b.d) (Int.mul_pos a.hd b.hd)

def Q.neg (a : Q) : Q :=
  Q.mk (-a.n) a.d a.hd

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul (a b : Q) : Q :=
  Q.mk (a.n * b.n) (a.d * b.d) (Int.mul_pos a.hd b.hd)

def Q.abs (a : Q) : Q :=
  if a.n ≥ 0 then a else Q.neg a

def Q.min (a b : Q) : Q :=
  if a.n * b.d ≤ b.n * a.d then a else b

theorem q_le_refl (a : Q) : Q.le a a := Int.le_refl _

theorem q_eqv_refl (a : Q) : Q.eqv a a := rfl

theorem q_eqv_le (a b : Q) (h : Q.eqv a b) : Q.le a b := by
  unfold Q.le Q.eqv at *; omega

theorem q_eqv_symm (a b : Q) (h : Q.eqv a b) : Q.eqv b a := by
  unfold Q.eqv at *; omega

theorem q_le_trans (a b c : Q) (hab : Q.le a b) (hbc : Q.le b c) : Q.le a c := by
  unfold Q.le at *
  have h1 : a.n * b.d * c.d ≤ b.n * a.d * c.d :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hd)
  have h2 : b.n * c.d * a.d ≤ c.n * b.d * a.d :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hd)
  have h3 : a.n * c.d * b.d ≤ c.n * a.d * b.d := by
    have e1 : a.n * c.d * b.d = a.n * b.d * c.d := by ac_rfl
    have e2 : b.n * a.d * c.d = b.n * c.d * a.d := by ac_rfl
    have e3 : c.n * b.d * a.d = c.n * a.d * b.d := by ac_rfl
    rw [e1, ← e3]
    exact Int.le_trans h1 (by rw [e2]; exact h2)
  exact Int.le_of_mul_le_mul_right h3 b.hd

theorem q_nonneg_iff (a : Q) : Q.le Q.zero a ↔ 0 ≤ a.n := by
  unfold Q.le Q.zero; simp

theorem q_add_le_add (a b c d : Q) (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (Q.add a c) (Q.add b d) := by
  unfold Q.le Q.add at *
  have h1 : a.n * b.d * (c.d * d.d) ≤ b.n * a.d * (c.d * d.d) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (Int.le_of_lt c.hd) (Int.le_of_lt d.hd))
  have h2 : c.n * d.d * (a.d * b.d) ≤ d.n * c.d * (a.d * b.d) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (Int.le_of_lt a.hd) (Int.le_of_lt b.hd))
  have lhs_eq :
      (a.n * c.d + c.n * a.d) * (b.d * d.d) =
      a.n * b.d * (c.d * d.d) + c.n * d.d * (a.d * b.d) := by
    rw [Int.add_mul]
    have t1 : a.n * c.d * (b.d * d.d) = a.n * b.d * (c.d * d.d) := by ac_rfl
    have t2 : c.n * a.d * (b.d * d.d) = c.n * d.d * (a.d * b.d) := by ac_rfl
    rw [t1, t2]
  have rhs_eq :
      (b.n * d.d + d.n * b.d) * (a.d * c.d) =
      b.n * a.d * (c.d * d.d) + d.n * c.d * (a.d * b.d) := by
    rw [Int.add_mul]
    have t1 : b.n * d.d * (a.d * c.d) = b.n * a.d * (c.d * d.d) := by ac_rfl
    have t2 : d.n * b.d * (a.d * c.d) = d.n * c.d * (a.d * b.d) := by ac_rfl
    rw [t1, t2]
  rw [lhs_eq, rhs_eq]
  exact Int.add_le_add h1 h2

theorem q_mul_le_mul_left (c a b : Q) (hc : Q.le Q.zero c) (hab : Q.le a b) :
    Q.le (Q.mul c a) (Q.mul c b) := by
  have hcn : 0 ≤ c.n := (q_nonneg_iff c).mp hc
  unfold Q.le Q.mul at *
  have h1 : (c.n * c.d) * (a.n * b.d) ≤ (c.n * c.d) * (b.n * a.d) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcn (Int.le_of_lt c.hd))
  have e1 : c.n * a.n * (c.d * b.d) = c.n * c.d * (a.n * b.d) := by ac_rfl
  have e2 : c.n * b.n * (c.d * a.d) = c.n * c.d * (b.n * a.d) := by ac_rfl
  rw [e1, e2]
  exact h1

theorem q_mul_nonneg (a b : Q) (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.mul a b) := by
  rw [q_nonneg_iff] at *
  exact Int.mul_nonneg ha hb

theorem q_add_nonneg (a b : Q) (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.add a b) := by
  have h := q_add_le_add Q.zero a Q.zero b ha hb
  have hz : Q.eqv Q.zero (Q.add Q.zero Q.zero) := by unfold Q.eqv Q.zero Q.add; simp
  exact q_le_trans Q.zero (Q.add Q.zero Q.zero) (Q.add a b) (q_eqv_le _ _ hz) h

theorem q_min_le_left (a b : Q) : Q.le (Q.min a b) a := by
  unfold Q.min Q.le
  split
  · exact Int.le_refl _
  · next h => omega

theorem q_min_le_right (a b : Q) : Q.le (Q.min a b) b := by
  unfold Q.min Q.le
  split
  · next h => exact h
  · exact Int.le_refl _

theorem q_min_nonneg (a b : Q) (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.min a b) := by
  unfold Q.min
  split
  · exact ha
  · exact hb

theorem q_abs_nonneg (a : Q) : Q.le Q.zero (Q.abs a) := by
  unfold Q.abs Q.neg Q.le Q.zero
  split
  · next h => simp; omega
  · next h => simp; omega

theorem q_mul_le_abs_mul (g u s : Q) (hu1 : Q.le (Q.neg s) u) (hu2 : Q.le u s) :
    Q.le (Q.mul g u) (Q.mul (Q.abs g) s) := by
  have hgd := Int.le_of_lt g.hd
  have hu1_raw : (-s.n) * u.d ≤ u.n * s.d := hu1
  have hu2_raw : u.n * s.d ≤ s.n * u.d := hu2
  unfold Q.abs
  split
  · next hg =>
    unfold Q.le Q.mul
    have h1 : (g.n * g.d) * (u.n * s.d) ≤ (g.n * g.d) * (s.n * u.d) :=
      Int.mul_le_mul_of_nonneg_left hu2_raw (Int.mul_nonneg hg hgd)
    have e1 : g.n * u.n * (g.d * s.d) = g.n * g.d * (u.n * s.d) := by ac_rfl
    have e2 : g.n * s.n * (g.d * u.d) = g.n * g.d * (s.n * u.d) := by ac_rfl
    rw [e1, e2]; exact h1
  · next hg =>
    unfold Q.le Q.mul Q.neg
    have hgn : 0 ≤ -g.n := by omega
    have hu1' : -(s.n * u.d) ≤ u.n * s.d := by
      have : (-s.n) * u.d = -(s.n * u.d) := Int.neg_mul s.n u.d
      omega
    have hu1'' : -(u.n * s.d) ≤ s.n * u.d := by omega
    have h1 : ((-g.n) * g.d) * (-(u.n * s.d)) ≤ ((-g.n) * g.d) * (s.n * u.d) :=
      Int.mul_le_mul_of_nonneg_left hu1'' (Int.mul_nonneg hgn hgd)
    have e1 : g.n * u.n * (g.d * s.d) = (-g.n) * g.d * (-(u.n * s.d)) := by
      have : (-g.n) * (-(u.n * s.d)) = g.n * (u.n * s.d) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      calc
        g.n * u.n * (g.d * s.d) = g.d * (g.n * (u.n * s.d)) := by ac_rfl
        _ = g.d * ((-g.n) * (-(u.n * s.d))) := by rw [this]
        _ = (-g.n) * g.d * (-(u.n * s.d)) := by ac_rfl
    have e2 : (-g.n) * s.n * (g.d * u.d) = (-g.n) * g.d * (s.n * u.d) := by ac_rfl
    rw [e1, e2]; exact h1

def sumQ : Nat → (Nat → Q) → Q
  | 0, _ => Q.zero
  | n + 1, f => Q.add (sumQ n f) (f n)

def listSumInt (z : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: rest => z i + listSumInt z rest

def listLenInt : List Nat → Int
  | [] => 0
  | _ :: rest => 1 + listLenInt rest

theorem q_add_zero_left (a : Q) : Q.eqv (Q.add Q.zero a) a := by
  unfold Q.eqv Q.add Q.zero; simp

theorem q_add_zero_right (a : Q) : Q.eqv (Q.add a Q.zero) a := by
  unfold Q.eqv Q.add Q.zero; simp

theorem q_add_comm (a b : Q) : Q.eqv (Q.add a b) (Q.add b a) := by
  unfold Q.eqv Q.add
  change (a.n * b.d + b.n * a.d) * (b.d * a.d) = (b.n * a.d + a.n * b.d) * (a.d * b.d)
  rw [Int.add_comm (a.n * b.d), Int.mul_comm b.d a.d]

theorem q_add_assoc (a b c : Q) : Q.eqv (Q.add (Q.add a b) c) (Q.add a (Q.add b c)) := by
  unfold Q.eqv Q.add
  change ((a.n * b.d + b.n * a.d) * c.d + c.n * (a.d * b.d)) * (a.d * (b.d * c.d)) =
         (a.n * (b.d * c.d) + (b.n * c.d + c.n * b.d) * a.d) * (a.d * b.d * c.d)
  simp only [Int.add_mul]
  have e1 : a.n * b.d * c.d * (a.d * (b.d * c.d)) = a.n * (b.d * c.d) * (a.d * b.d * c.d) := by ac_rfl
  have e2 : b.n * a.d * c.d * (a.d * (b.d * c.d)) = b.n * c.d * a.d * (a.d * b.d * c.d) := by ac_rfl
  have e3 : c.n * (a.d * b.d) * (a.d * (b.d * c.d)) = c.n * b.d * a.d * (a.d * b.d * c.d) := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem q_mul_add_left (c a b : Q) : Q.eqv (Q.mul c (Q.add a b)) (Q.add (Q.mul c a) (Q.mul c b)) := by
  unfold Q.eqv Q.mul Q.add
  change c.n * (a.n * b.d + b.n * a.d) * (c.d * a.d * (c.d * b.d)) =
         (c.n * a.n * (c.d * b.d) + c.n * b.n * (c.d * a.d)) * (c.d * (a.d * b.d))
  simp only [Int.add_mul, Int.mul_add]
  have e1 : c.n * (a.n * b.d) * (c.d * a.d * (c.d * b.d)) =
            c.n * a.n * (c.d * b.d) * (c.d * (a.d * b.d)) := by ac_rfl
  have e2 : c.n * (b.n * a.d) * (c.d * a.d * (c.d * b.d)) =
            c.n * b.n * (c.d * a.d) * (c.d * (a.d * b.d)) := by ac_rfl
  rw [e1, e2]

theorem q_mul_add_right (a b c : Q) : Q.eqv (Q.mul (Q.add a b) c) (Q.add (Q.mul a c) (Q.mul b c)) := by
  unfold Q.eqv Q.mul Q.add
  change (a.n * b.d + b.n * a.d) * c.n * (a.d * c.d * (b.d * c.d)) =
         (a.n * c.n * (b.d * c.d) + b.n * c.n * (a.d * c.d)) * (a.d * b.d * c.d)
  simp only [Int.add_mul]
  have e1 : a.n * b.d * c.n * (a.d * c.d * (b.d * c.d)) =
            a.n * c.n * (b.d * c.d) * (a.d * b.d * c.d) := by ac_rfl
  have e2 : b.n * a.d * c.n * (a.d * c.d * (b.d * c.d)) =
            b.n * c.n * (a.d * c.d) * (a.d * b.d * c.d) := by ac_rfl
  rw [e1, e2]

theorem q_mul_zero_left (a : Q) : Q.eqv (Q.mul Q.zero a) Q.zero := by
  unfold Q.eqv Q.mul Q.zero; simp

theorem q_mul_zero_right (a : Q) : Q.eqv (Q.mul a Q.zero) Q.zero := by
  unfold Q.eqv Q.mul Q.zero; simp

theorem q_mul_one_left (a : Q) : Q.eqv (Q.mul Q.one a) a := by
  unfold Q.eqv Q.mul Q.one; simp

theorem q_mul_one_right (a : Q) : Q.eqv (Q.mul a Q.one) a := by
  unfold Q.eqv Q.mul Q.one; simp

theorem q_mul_assoc (a b c : Q) : Q.eqv (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) := by
  unfold Q.eqv Q.mul
  change a.n * b.n * c.n * (a.d * (b.d * c.d)) = a.n * (b.n * c.n) * (a.d * b.d * c.d)
  ac_rfl

theorem q_eqv_trans (a b c : Q) (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  have h1 := q_le_trans a b c (q_eqv_le a b hab) (q_eqv_le b c hbc)
  have h2 := q_le_trans c b a (q_eqv_le c b (q_eqv_symm b c hbc)) (q_eqv_le b a (q_eqv_symm a b hab))
  unfold Q.le Q.eqv at *; omega

theorem q_eqv_add (a b c d : Q) (hab : Q.eqv a b) (hcd : Q.eqv c d) :
    Q.eqv (Q.add a c) (Q.add b d) := by
  have h1 := q_add_le_add a b c d (q_eqv_le _ _ hab) (q_eqv_le _ _ hcd)
  have h2 := q_add_le_add b a d c (q_eqv_le _ _ (q_eqv_symm _ _ hab)) (q_eqv_le _ _ (q_eqv_symm _ _ hcd))
  unfold Q.le Q.eqv at *; omega

theorem q_eqv_mul_right (a b c : Q) (hab : Q.eqv a b) : Q.eqv (Q.mul a c) (Q.mul b c) := by
  unfold Q.eqv Q.mul at *
  change a.n * c.n * (b.d * c.d) = b.n * c.n * (a.d * c.d)
  calc
    a.n * c.n * (b.d * c.d) = (a.n * b.d) * (c.n * c.d) := by ac_rfl
    _ = (b.n * a.d) * (c.n * c.d) := by rw [hab]
    _ = b.n * c.n * (a.d * c.d) := by ac_rfl

theorem sumQ_le (n : Nat) (f g : Nat → Q) (h : ∀ i, i < n → Q.le (f i) (g i)) :
    Q.le (sumQ n f) (sumQ n g) := by
  induction n with
  | zero => exact q_le_refl Q.zero
  | succ k ih =>
    unfold sumQ
    exact q_add_le_add _ _ _ _ (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumQ_nonneg (n : Nat) (f : Nat → Q) (h : ∀ i, i < n → Q.le Q.zero (f i)) :
    Q.le Q.zero (sumQ n f) := by
  induction n with
  | zero => exact q_le_refl Q.zero
  | succ k ih =>
    unfold sumQ
    exact q_add_nonneg _ _ (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumQ_mem_le (n : Nat) (f : Nat → Q) (hnn : ∀ i, i < n → Q.le Q.zero (f i))
    (j : Nat) (hj : j < n) : Q.le (f j) (sumQ n f) := by
  induction n with
  | zero => cases hj
  | succ k ih =>
    unfold sumQ
    cases Nat.decEq j k with
    | isTrue hjk =>
    · subst hjk
      have h0 := sumQ_nonneg j f (fun i hi => hnn i (by omega))
      have ha := q_add_le_add Q.zero (sumQ j f) (f j) (f j) h0 (q_le_refl (f j))
      exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_add_zero_left (f j)))) ha
    | isFalse hjk =>
      have hjk' : j < k := by omega
      have h1 := ih (fun i hi => hnn i (by omega)) hjk'
      have h2 := hnn k (by omega)
      have ha := q_add_le_add (f j) (sumQ k f) Q.zero (f k) h1 h2
      exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_add_zero_right (f j)))) ha

theorem sumQ_add (n : Nat) (f g : Nat → Q) :
    Q.eqv (sumQ n (fun i => Q.add (f i) (g i))) (Q.add (sumQ n f) (sumQ n g)) := by
  induction n with
  | zero =>
    unfold sumQ
    exact q_eqv_symm _ _ (q_add_zero_left Q.zero)
  | succ k ih =>
    unfold sumQ
    have h1 := q_eqv_add _ _ _ _ ih (q_eqv_refl (Q.add (f k) (g k)))
    have h2 : Q.eqv (Q.add (Q.add (sumQ k f) (sumQ k g)) (Q.add (f k) (g k)))
                    (Q.add (Q.add (sumQ k f) (f k)) (Q.add (sumQ k g) (g k))) := by
      have s1 := q_add_assoc (sumQ k f) (sumQ k g) (Q.add (f k) (g k))
      have s2 := q_eqv_add _ _ _ _ (q_eqv_refl (sumQ k f)) (q_eqv_symm _ _ (q_add_assoc (sumQ k g) (f k) (g k)))
      have s3 := q_eqv_add _ _ _ _ (q_eqv_refl (sumQ k f)) (q_eqv_add _ _ _ _ (q_add_comm (sumQ k g) (f k)) (q_eqv_refl (g k)))
      have s4 := q_eqv_add _ _ _ _ (q_eqv_refl (sumQ k f)) (q_add_assoc (f k) (sumQ k g) (g k))
      have s5 := q_eqv_symm _ _ (q_add_assoc (sumQ k f) (f k) (Q.add (sumQ k g) (g k)))
      exact q_eqv_trans _ _ _ s1 (q_eqv_trans _ _ _ s2 (q_eqv_trans _ _ _ s3 (q_eqv_trans _ _ _ s4 s5)))
    exact q_eqv_trans _ _ _ h1 h2

theorem sumQ_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    Q.eqv (sumQ n (fun i => Q.mul c (f i))) (Q.mul c (sumQ n f)) := by
  induction n with
  | zero =>
    unfold sumQ
    exact q_eqv_symm _ _ (q_mul_zero_right c)
  | succ k ih =>
    unfold sumQ
    have h1 := q_eqv_add _ _ _ _ ih (q_eqv_refl (Q.mul c (f k)))
    exact q_eqv_trans _ _ _ h1 (q_eqv_symm _ _ (q_mul_add_left c (sumQ k f) (f k)))

theorem sumQ_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    Q.eqv (sumQ n (fun i => Q.mul (f i) c)) (Q.mul (sumQ n f) c) := by
  induction n with
  | zero =>
    unfold sumQ
    exact q_eqv_symm _ _ (q_mul_zero_left c)
  | succ k ih =>
    unfold sumQ
    have h1 := q_eqv_add _ _ _ _ ih (q_eqv_refl (Q.mul (f k) c))
    exact q_eqv_trans _ _ _ h1 (q_eqv_symm _ _ (q_mul_add_right (sumQ k f) (f k) c))

theorem sumQ_swap (m n : Nat) (f : Nat → Nat → Q) :
    Q.eqv (sumQ m (fun i => sumQ n (fun j => f i j)))
          (sumQ n (fun j => sumQ m (fun i => f i j))) := by
  induction m with
  | zero =>
    unfold sumQ
    induction n with
    | zero => exact q_eqv_refl Q.zero
    | succ k ih =>
      unfold sumQ
      exact q_eqv_trans _ _ _ (q_eqv_symm _ _ (q_add_zero_right Q.zero))
        (q_eqv_add _ _ _ _ ih (q_eqv_refl Q.zero))
  | succ k ih =>
    have hstep : sumQ (k + 1) (fun i => sumQ n (fun j => f i j)) =
                 Q.add (sumQ k (fun i => sumQ n (fun j => f i j))) (sumQ n (fun j => f k j)) := rfl
    rw [hstep]
    have h1 := q_eqv_add _ _ _ _ ih (q_eqv_refl (sumQ n (fun j => f k j)))
    exact q_eqv_trans _ _ _ h1 (q_eqv_symm _ _ (sumQ_add n (fun j => sumQ k (fun i => f i j)) (fun j => f k j)))

/-! ### 1. Ramp-Loss l1-SVM Model & 1-Fold l1-Gradient Aggregation Cut Soundness -/

structure SVMInstance where
  n : Nat
  y : Nat → Q
  A : Nat → Nat → Q
  cs : Nat → Q
  cx : Nat → Q
  cz : Nat → Q
  bigM : Q

structure SVMSolution where
  s : Nat → Q
  u : Nat → Q
  b : Q
  xi : Nat → Q
  z : Nat → Int

def Feasible (inst : SVMInstance) (sol : SVMSolution) : Prop :=
  (∀ j, j < inst.n → Q.le Q.zero (sol.s j)) ∧
  (∀ j, j < inst.n → Q.le (Q.neg (sol.s j)) (sol.u j) ∧ Q.le (sol.u j) (sol.s j)) ∧
  (∀ i, i < inst.n → Q.le Q.zero (sol.xi i) ∧ Q.le (sol.xi i) Q.two) ∧
  (∀ i, i < inst.n → sol.z i = 0 ∨ sol.z i = 1) ∧
  (∀ i, i < inst.n →
    Q.le Q.one
      (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                    (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
             (Q.mul (inst.y i) sol.b)))

def svmObj (inst : SVMInstance) (sol : SVMSolution) : Q :=
  Q.add (Q.add (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j)))
               (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i))))
        (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i))))

structure OneFoldCut where
  lam : Nat → Q

def ValidOneFold (inst : SVMInstance) (cut : OneFoldCut) : Prop :=
  (∀ i, i < inst.n → Q.le Q.zero (cut.lam i)) ∧
  Q.eqv (sumQ inst.n cut.lam) Q.one ∧
  Q.eqv (sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.y i))) Q.zero

def cutGrad (inst : SVMInstance) (cut : OneFoldCut) (j : Nat) : Q :=
  sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.A i j))

def cutZCoeff (inst : SVMInstance) (cut : OneFoldCut) (i : Nat) : Q :=
  Q.min Q.one (Q.mul inst.bigM (cut.lam i))

def cutLHS (inst : SVMInstance) (cut : OneFoldCut) (sol : SVMSolution) : Q :=
  Q.add (Q.add (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j)))
               (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i))))
        (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i))))


theorem bounded_bool_cases (n : Nat) (P : Nat → Bool) :
    (∃ i, i < n ∧ P i = true) ∨ (∀ i, i < n → P i = false) := by
  induction n with
  | zero => right; intro i hi; cases hi
  | succ k ih =>
    cases hp : P k with
    | true => left; exact ⟨k, by omega, hp⟩
    | false =>
      cases ih with
      | inl hex =>
        rcases hex with ⟨i, hi, hpi⟩
        left; exact ⟨i, by omega, hpi⟩
      | inr hall =>
        right; intro i hi
        cases Nat.decEq i k with
        | isTrue heq => subst heq; exact hp
        | isFalse hne => exact hall i (by omega)

theorem one_fold_cut_sound (inst : SVMInstance) (cut : OneFoldCut) (sol : SVMSolution)
    (hM : Q.le Q.zero inst.bigM)
    (hfeas : Feasible inst sol) (hcut : ValidOneFold inst cut) :
    Q.le Q.one (cutLHS inst cut sol) := by
  rcases hfeas with ⟨hs_nn, hu_abs, hxi_bnd, hz_bin, hrows⟩
  rcases hcut with ⟨hlam_nn, hsum1, hylam0⟩
  have hterm_s_nn : Q.le Q.zero (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j))) :=
    sumQ_nonneg inst.n _ (fun j hj => q_mul_nonneg _ _ (q_abs_nonneg _) (hs_nn j hj))
  have hterm_xi_nn : Q.le Q.zero (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i))) :=
    sumQ_nonneg inst.n _ (fun i hi => q_mul_nonneg _ _ (hlam_nn i hi) (hxi_bnd i hi).1)
  have hcz_nn : ∀ i, i < inst.n → Q.le Q.zero (Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i))) := by
    intro i hi
    have h1 : Q.le Q.zero (cutZCoeff inst cut i) :=
      q_min_nonneg Q.one _ (by unfold Q.le Q.zero Q.one; decide) (q_mul_nonneg _ _ hM (hlam_nn i hi))
    have h2 : Q.le Q.zero (Q.ofInt (sol.z i)) := by
      unfold Q.le Q.zero Q.ofInt
      rcases hz_bin i hi with hz0 | hz1
      · rw [hz0]; decide
      · rw [hz1]; decide
    exact q_mul_nonneg _ _ h1 h2
  let capB : Nat → Bool := fun i => decide (sol.z i = 1) && decide (Q.one.n * (Q.mul inst.bigM (cut.lam i)).d ≤ (Q.mul inst.bigM (cut.lam i)).n * Q.one.d)
  cases bounded_bool_cases inst.n capB with
  | inl hcapB =>
    have hcap : ∃ i, i < inst.n ∧ sol.z i = 1 ∧ Q.le Q.one (Q.mul inst.bigM (cut.lam i)) := by
      rcases hcapB with ⟨i0, hi0, hcb⟩
      have hb : decide (sol.z i0 = 1) = true ∧ decide (Q.one.n * (Q.mul inst.bigM (cut.lam i0)).d ≤ (Q.mul inst.bigM (cut.lam i0)).n * Q.one.d) = true :=
        Bool.and_eq_true_iff.mp hcb
      have hml : Q.one.n * (Q.mul inst.bigM (cut.lam i0)).d ≤ (Q.mul inst.bigM (cut.lam i0)).n * Q.one.d := of_decide_eq_true hb.2
      exact ⟨i0, hi0, of_decide_eq_true hb.1, hml⟩
    rcases hcap with ⟨i0, hi0, hz1, hml⟩
    have hmin_eq : Q.le Q.one (Q.mul (cutZCoeff inst cut i0) (Q.ofInt (sol.z i0))) := by
      rw [hz1]
      have hmin1 : Q.le Q.one (cutZCoeff inst cut i0) := by
        unfold cutZCoeff Q.min
        split
        · exact q_le_refl Q.one
        · exact hml
      exact q_le_trans _ _ _ hmin1 (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_one_right _)))
    have hsum_z := sumQ_mem_le inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i))) hcz_nn i0 hi0
    have hz_ge1 := q_le_trans _ _ _ hmin_eq hsum_z
    have h12 := q_add_nonneg _ _ hterm_s_nn hterm_xi_nn
    have htot := q_add_le_add Q.zero _ Q.one _ h12 hz_ge1
    exact q_le_trans Q.one (Q.add Q.zero Q.one) (cutLHS inst cut sol)
      (q_eqv_le _ _ (q_eqv_symm _ _ (q_add_zero_left Q.one))) htot
  | inr hnocapB =>
    have hcap : ¬ ∃ i, i < inst.n ∧ sol.z i = 1 ∧ Q.le Q.one (Q.mul inst.bigM (cut.lam i)) := by
      intro h
      rcases h with ⟨i0, hi0, hz1, hml⟩
      have hf := hnocapB i0 hi0
      have hml' : Q.one.n * (Q.mul inst.bigM (cut.lam i0)).d ≤ (Q.mul inst.bigM (cut.lam i0)).n * Q.one.d := hml
      have ht : capB i0 = true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz1, decide_eq_true hml'⟩
      rw [ht] at hf; cases hf
    have hrow_agg : Q.le (sumQ inst.n cut.lam)
        (sumQ inst.n (fun i =>
          Q.mul (cut.lam i)
            (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                          (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                   (Q.mul (inst.y i) sol.b)))) := by
      apply sumQ_le
      intro i hi
      have hr := q_mul_le_mul_left (cut.lam i) Q.one _ (hlam_nn i hi) (hrows i hi)
      exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_one_right (cut.lam i)))) hr
    have hsplit : Q.eqv
        (sumQ inst.n (fun i =>
          Q.mul (cut.lam i)
            (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                          (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                   (Q.mul (inst.y i) sol.b))))
        (Q.add (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                             (sumQ inst.n (fun i => Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i)))))
                      (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j))))
               (Q.mul (sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.y i))) sol.b)) := by
      have step1 : ∀ i, Q.eqv
          (Q.mul (cut.lam i)
            (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                          (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                   (Q.mul (inst.y i) sol.b)))
          (Q.add (Q.add (Q.add (Q.mul (cut.lam i) (sol.xi i))
                               (Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))))
                        (sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
                 (Q.mul (Q.mul (cut.lam i) (inst.y i)) sol.b)) := by
        intro i
        have e1 := q_mul_add_left (cut.lam i)
          (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                 (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
          (Q.mul (inst.y i) sol.b)
        have e2 := q_mul_add_left (cut.lam i)
          (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
          (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))
        have e3 := q_mul_add_left (cut.lam i) (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i)))
        have ez : Q.eqv (Q.mul (cut.lam i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                        (Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))) := by
          unfold Q.eqv Q.mul
          change (cut.lam i).n * (inst.bigM.n * (Q.ofInt (sol.z i)).n) * (inst.bigM.d * (cut.lam i).d * (Q.ofInt (sol.z i)).d) =
                 inst.bigM.n * (cut.lam i).n * (Q.ofInt (sol.z i)).n * ((cut.lam i).d * (inst.bigM.d * (Q.ofInt (sol.z i)).d))
          ac_rfl
        have ea : Q.eqv (Q.mul (cut.lam i) (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                        (sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))) := by
          have ea1 := q_eqv_symm _ _ (sumQ_mul_left inst.n (cut.lam i) (fun j => Q.mul (inst.A i j) (sol.u j)))
          have ea2 : ∀ j, j < inst.n → Q.eqv (Q.mul (cut.lam i) (Q.mul (inst.A i j) (sol.u j)))
                                             (Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j)) :=
            fun j _ => q_eqv_symm _ _ (q_mul_assoc (cut.lam i) (inst.A i j) (sol.u j))
          have ea3 : Q.eqv (sumQ inst.n (fun j => Q.mul (cut.lam i) (Q.mul (inst.A i j) (sol.u j))))
                           (sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))) := by
            have hl := sumQ_le inst.n _ _ (fun j hj => q_eqv_le _ _ (ea2 j hj))
            have hr := sumQ_le inst.n _ _ (fun j hj => q_eqv_le _ _ (q_eqv_symm _ _ (ea2 j hj)))
            unfold Q.le Q.eqv at *; omega
          exact q_eqv_trans _ _ _ ea1 ea3
        have eb := q_eqv_symm _ _ (q_mul_assoc (cut.lam i) (inst.y i) sol.b)
        exact q_eqv_trans _ _ _ e1
          (q_eqv_add _ _ _ _
            (q_eqv_trans _ _ _ e2
              (q_eqv_add _ _ _ _ (q_eqv_trans _ _ _ e3 (q_eqv_add _ _ _ _ (q_eqv_refl _) ez)) ea))
            eb)
      have hsum_eq : Q.eqv
          (sumQ inst.n (fun i => Q.mul (cut.lam i)
            (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                          (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                   (Q.mul (inst.y i) sol.b))))
          (sumQ inst.n (fun i =>
            Q.add (Q.add (Q.add (Q.mul (cut.lam i) (sol.xi i))
                               (Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))))
                         (sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
                  (Q.mul (Q.mul (cut.lam i) (inst.y i)) sol.b))) := by
        have hl := sumQ_le inst.n _ _ (fun i _ => q_eqv_le _ _ (step1 i))
        have hr := sumQ_le inst.n _ _ (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (step1 i)))
        unfold Q.le Q.eqv at *; omega
      have p1 := sumQ_add inst.n
        (fun i => Q.add (Q.add (Q.mul (cut.lam i) (sol.xi i))
                               (Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))))
                        (sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
        (fun i => Q.mul (Q.mul (cut.lam i) (inst.y i)) sol.b)
      have p2 := sumQ_add inst.n
        (fun i => Q.add (Q.mul (cut.lam i) (sol.xi i))
                        (Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))))
        (fun i => sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j)))
      have p3 := sumQ_add inst.n
        (fun i => Q.mul (cut.lam i) (sol.xi i))
        (fun i => Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i)))
      have p_swap : Q.eqv
          (sumQ inst.n (fun i => sumQ inst.n (fun j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
          (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j))) := by
        have sw := sumQ_swap inst.n inst.n (fun i j => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))
        have mr : Q.eqv
            (sumQ inst.n (fun j => sumQ inst.n (fun i => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
            (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j))) := by
          have hl := sumQ_le inst.n (fun j => sumQ inst.n (fun i => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))) (fun j => Q.mul (cutGrad inst cut j) (sol.u j)) (fun j _ => q_eqv_le _ _ (sumQ_mul_right inst.n (fun i => Q.mul (cut.lam i) (inst.A i j)) (sol.u j)))
          have hr := sumQ_le inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j)) (fun j => sumQ inst.n (fun i => Q.mul (Q.mul (cut.lam i) (inst.A i j)) (sol.u j))) (fun j _ => q_eqv_le _ _ (q_eqv_symm _ _ (sumQ_mul_right inst.n (fun i => Q.mul (cut.lam i) (inst.A i j)) (sol.u j))))
          unfold Q.le Q.eqv at *; omega
        exact q_eqv_trans _ _ _ sw mr
      have p_b := sumQ_mul_right inst.n (fun i => Q.mul (cut.lam i) (inst.y i)) sol.b
      exact q_eqv_trans _ _ _ hsum_eq
        (q_eqv_trans _ _ _ p1
          (q_eqv_add _ _ _ _
            (q_eqv_trans _ _ _ p2 (q_eqv_add _ _ _ _ p3 p_swap))
            p_b))
    have h_b0 : Q.le (Q.mul (sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.y i))) sol.b) Q.zero := by
      have e1 := q_eqv_mul_right _ _ sol.b hylam0
      exact q_eqv_le _ _ (q_eqv_trans _ _ _ e1 (q_mul_zero_left sol.b))
    have h_gu : Q.le (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j)))
                     (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j))) :=
      sumQ_le inst.n _ _ (fun j hj => q_mul_le_abs_mul _ _ _ (hu_abs j hj).1 (hu_abs j hj).2)
    have h_z : Q.le (sumQ inst.n (fun i => Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i))))
                    (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))) := by
      apply sumQ_le
      intro i hi
      rcases hz_bin i hi with hz0 | hz1
      · rw [hz0]
        unfold Q.le Q.mul Q.ofInt; simp only [Int.mul_zero, Int.zero_mul]; exact Int.le_refl 0
      · rw [hz1]
        have hlt : ¬ Q.le Q.one (Q.mul inst.bigM (cut.lam i)) := fun hm => hcap ⟨i, hi, hz1, hm⟩
        have hcz_eq : cutZCoeff inst cut i = Q.mul inst.bigM (cut.lam i) := by
          unfold cutZCoeff Q.min
          split
          · next hle => exact False.elim (hlt hle)
          · rfl
        rw [hcz_eq]
        exact q_le_refl _
    have h1_le_agg := q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ hsum1))
      (q_le_trans _ _ _ hrow_agg (q_eqv_le _ _ hsplit))
    have h_rhs_le : Q.le
        (Q.add (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                             (sumQ inst.n (fun i => Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i)))))
                      (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j))))
               (Q.mul (sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.y i))) sol.b))
        (cutLHS inst cut sol) := by
      have s1 := q_add_le_add
        (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                      (sumQ inst.n (fun i => Q.mul (Q.mul inst.bigM (cut.lam i)) (Q.ofInt (sol.z i)))))
               (sumQ inst.n (fun j => Q.mul (cutGrad inst cut j) (sol.u j))))
        (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                      (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))))
               (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j))))
        (Q.mul (sumQ inst.n (fun i => Q.mul (cut.lam i) (inst.y i))) sol.b)
        Q.zero
        (q_add_le_add _ _ _ _ (q_add_le_add _ _ _ _ (q_le_refl _) h_z) h_gu)
        h_b0
      have s2 : Q.eqv
          (Q.add (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                               (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))))
                        (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j))))
                 Q.zero)
          (cutLHS inst cut sol) := by
        have r0 := q_add_zero_right
          (Q.add (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                        (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))))
                 (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j))))
        have r1 := q_add_comm
          (Q.add (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
                 (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))))
          (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j)))
        have r2 := q_eqv_symm _ _ (q_add_assoc
          (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst cut j)) (sol.s j)))
          (sumQ inst.n (fun i => Q.mul (cut.lam i) (sol.xi i)))
          (sumQ inst.n (fun i => Q.mul (cutZCoeff inst cut i) (Q.ofInt (sol.z i)))))
        exact q_eqv_trans _ _ _ r0 (q_eqv_trans _ _ _ r1 r2)
      exact q_le_trans _ _ _ s1 (q_eqv_le _ _ s2)
    exact q_le_trans _ _ _ h1_le_agg h_rhs_le

/-! ### 2. Binary Partition Disjunctions (var, set0, set1, setk) Completeness -/

inductive Disj where
  | var (i : Nat)
  | set0 (S : List Nat)
  | set1 (S : List Nat)
  | setk (S : List Nat) (k : Int)

def holdsLeft (d : Disj) (z : Nat → Int) : Prop :=
  match d with
  | Disj.var i => z i = 0
  | Disj.set0 S => ∀ i, i ∈ S → z i = 0
  | Disj.set1 S => listSumInt z S ≤ listLenInt S - 1
  | Disj.setk S k => listSumInt z S ≤ k

def holdsRight (d : Disj) (z : Nat → Int) : Prop :=
  match d with
  | Disj.var i => z i = 1
  | Disj.set0 S => 1 ≤ listSumInt z S
  | Disj.set1 S => ∀ i, i ∈ S → z i = 1
  | Disj.setk S k => k + 1 ≤ listSumInt z S

theorem listSumInt_nonneg_of_bin (z : Nat → Int) (S : List Nat)
    (hbin : ∀ i, i ∈ S → z i = 0 ∨ z i = 1) : 0 ≤ listSumInt z S := by
  induction S with
  | nil => unfold listSumInt; omega
  | cons a rest ih =>
    unfold listSumInt
    have ha := hbin a (List.Mem.head rest)
    have hr := ih (fun i hi => hbin i (List.Mem.tail a hi))
    rcases ha with h0 | h1 <;> omega

theorem listSumInt_le_len_of_bin (z : Nat → Int) (S : List Nat)
    (hbin : ∀ i, i ∈ S → z i = 0 ∨ z i = 1) : listSumInt z S ≤ listLenInt S := by
  induction S with
  | nil => unfold listSumInt listLenInt; omega
  | cons a rest ih =>
    unfold listSumInt
    have ha := hbin a (List.Mem.head rest)
    have hr := ih (fun i hi => hbin i (List.Mem.tail a hi))
    unfold listLenInt
    rcases ha with h0 | h1 <;> omega

theorem listSumInt_pos_of_mem_one (z : Nat → Int) (S : List Nat)
    (hbin : ∀ i, i ∈ S → z i = 0 ∨ z i = 1) (j : Nat) (hj : j ∈ S) (hz : z j = 1) :
    1 ≤ listSumInt z S := by
  induction S with
  | nil => cases hj
  | cons a rest ih =>
    unfold listSumInt
    cases hj with
    | head =>
      have hr := listSumInt_nonneg_of_bin z rest (fun i hi => hbin i (List.Mem.tail j hi))
      omega
    | tail _ hmem =>
      have ha := hbin a (List.Mem.head rest)
      have hr := ih (fun i hi => hbin i (List.Mem.tail a hi)) hmem
      rcases ha with h0 | h1 <;> omega

theorem listSumInt_lt_len_of_mem_zero (z : Nat → Int) (S : List Nat)
    (hbin : ∀ i, i ∈ S → z i = 0 ∨ z i = 1) (j : Nat) (hj : j ∈ S) (hz : z j = 0) :
    listSumInt z S ≤ listLenInt S - 1 := by
  induction S with
  | nil => cases hj
  | cons a rest ih =>
    unfold listSumInt listLenInt
    cases hj with
    | head =>
      have hr := listSumInt_le_len_of_bin z rest (fun i hi => hbin i (List.Mem.tail j hi))
      omega
    | tail _ hmem =>
      have ha := hbin a (List.Mem.head rest)
      have hr := ih (fun i hi => hbin i (List.Mem.tail a hi)) hmem
      rcases ha with h0 | h1 <;> omega

def disjInBounds (n : Nat) (d : Disj) : Prop :=
  match d with
  | Disj.var i => i < n
  | Disj.set0 S => ∀ i, i ∈ S → i < n
  | Disj.set1 S => ∀ i, i ∈ S → i < n
  | Disj.setk S _ => ∀ i, i ∈ S → i < n

theorem branch_disjunction_complete (n : Nat) (d : Disj) (z : Nat → Int)
    (hbd : disjInBounds n d) (hbin : ∀ i, i < n → z i = 0 ∨ z i = 1) :
    holdsLeft d z ∨ holdsRight d z := by
  cases d with
  | var i =>
    unfold holdsLeft holdsRight
    exact hbin i hbd
  | set0 S =>
    unfold holdsLeft holdsRight
    have hsplit : (∀ i, i ∈ S → z i = 0) ∨ (∃ j, j ∈ S ∧ z j = 1) := by
      induction S with
      | nil => left; intro i hi; cases hi
      | cons a rest ih =>
        rcases hbin a (hbd a (List.Mem.head rest)) with ha0 | ha1
        · rcases ih (fun i hi => hbd i (List.Mem.tail a hi)) with hall | ⟨j, hj, hj1⟩
          · left; intro i hi
            cases hi with
            | head => exact ha0
            | tail _ hm => exact hall i hm
          · right; exact ⟨j, List.Mem.tail a hj, hj1⟩
        · right; exact ⟨a, List.Mem.head rest, ha1⟩
    rcases hsplit with hall | ⟨j, hj, hj1⟩
    · exact Or.inl hall
    · exact Or.inr (listSumInt_pos_of_mem_one z S (fun i hi => hbin i (hbd i hi)) j hj hj1)
  | set1 S =>
    unfold holdsLeft holdsRight
    have hsplit : (∀ i, i ∈ S → z i = 1) ∨ (∃ j, j ∈ S ∧ z j = 0) := by
      induction S with
      | nil => left; intro i hi; cases hi
      | cons a rest ih =>
        rcases hbin a (hbd a (List.Mem.head rest)) with ha0 | ha1
        · right; exact ⟨a, List.Mem.head rest, ha0⟩
        · rcases ih (fun i hi => hbd i (List.Mem.tail a hi)) with hall | ⟨j, hj, hj0⟩
          · left; intro i hi
            cases hi with
            | head => exact ha1
            | tail _ hm => exact hall i hm
          · right; exact ⟨j, List.Mem.tail a hj, hj0⟩
    rcases hsplit with hall | ⟨j, hj, hj0⟩
    · exact Or.inr hall
    · exact Or.inl (listSumInt_lt_len_of_mem_zero z S (fun i hi => hbin i (hbd i hi)) j hj hj0)
  | setk S k =>
    unfold holdsLeft holdsRight
    omega

/-! ### 3. Leaf Weak Duality & Reduced-Cost Soundness -/

theorem reduced_cost_s_term (c r s : Q) (hs : Q.le Q.zero s) (hcr : Q.le r c) :
    Q.le (Q.mul r s) (Q.mul c s) := by
  have h := q_mul_le_mul_left s r c hs hcr
  have e1 : Q.eqv (Q.mul r s) (Q.mul s r) := by
    unfold Q.eqv Q.mul; change r.n * s.n * (s.d * r.d) = s.n * r.n * (r.d * s.d); ac_rfl
  have e2 : Q.eqv (Q.mul s c) (Q.mul c s) := by
    unfold Q.eqv Q.mul; change s.n * c.n * (c.d * s.d) = c.n * s.n * (s.d * c.d); ac_rfl
  exact q_le_trans _ _ _ (q_eqv_le _ _ e1) (q_le_trans _ _ _ h (q_eqv_le _ _ e2))

theorem reduced_cost_xi_term (c r xi : Q) (hlo : Q.le Q.zero xi) (hhi : Q.le xi Q.two) :
    Q.le (Q.add (Q.mul r xi) (Q.mul Q.two (Q.min Q.zero (Q.sub c r)))) (Q.mul c xi) := by
  have hsub : Q.le (Q.mul Q.two (Q.min Q.zero (Q.sub c r))) (Q.mul (Q.sub c r) xi) := by
    unfold Q.min
    split
    · next hnn =>
      have h0 : Q.eqv (Q.mul Q.two Q.zero) Q.zero := q_mul_zero_right Q.two
      have h1 : Q.le Q.zero (Q.mul (Q.sub c r) xi) := q_mul_nonneg _ _ hnn hlo
      exact q_le_trans _ _ _ (q_eqv_le _ _ h0) h1
    · next hneg =>
      have h_xi_le : xi.n ≤ 2 * xi.d := by
        have h : xi.n * 1 ≤ 2 * xi.d := hhi; omega
      have hdiff_le : c.n * r.d + (-r.n) * c.d ≤ 0 := by
        have h : ¬ (0 * (c.d * r.d) ≤ (c.n * r.d + (-r.n) * c.d) * 1) := hneg
        omega
      have hneg_pos : 0 ≤ -(c.n * r.d + (-r.n) * c.d) := by omega
      have hmul : (-(c.n * r.d + (-r.n) * c.d)) * xi.n ≤
                  (-(c.n * r.d + (-r.n) * c.d)) * (2 * xi.d) :=
        Int.mul_le_mul_of_nonneg_left h_xi_le hneg_pos
      have hd_pos : 0 ≤ c.d * r.d := Int.mul_nonneg (Int.le_of_lt c.hd) (Int.le_of_lt r.hd)
      have hstep : 2 * (c.n * r.d + (-r.n) * c.d) * xi.d ≤ (c.n * r.d + (-r.n) * c.d) * xi.n := by
        have eL : (-(c.n * r.d + (-r.n) * c.d)) * xi.n = -((c.n * r.d + (-r.n) * c.d) * xi.n) :=
          Int.neg_mul _ _
        have eR : (-(c.n * r.d + (-r.n) * c.d)) * (2 * xi.d) = -(2 * (c.n * r.d + (-r.n) * c.d) * xi.d) := by
          rw [Int.neg_mul]; congr 1; ac_rfl
        omega
      have hfinal := Int.mul_le_mul_of_nonneg_right hstep hd_pos
      unfold Q.le Q.mul Q.two Q.sub Q.add Q.neg
      change 2 * (c.n * r.d + (-r.n) * c.d) * (c.d * r.d * xi.d) ≤
             (c.n * r.d + (-r.n) * c.d) * xi.n * (1 * (c.d * r.d))
      have e1 : 2 * (c.n * r.d + (-r.n) * c.d) * (c.d * r.d * xi.d) =
                2 * (c.n * r.d + (-r.n) * c.d) * xi.d * (c.d * r.d) := by ac_rfl
      rw [e1, Int.one_mul]
      exact hfinal
  have hcomb := q_add_le_add _ _ _ _ (q_le_refl (Q.mul r xi)) hsub
  have hid : Q.eqv (Q.add (Q.mul r xi) (Q.mul (Q.sub c r) xi)) (Q.mul c xi) := by
    unfold Q.eqv Q.add Q.mul Q.sub Q.neg
    change (r.n * xi.n * (c.d * r.d * xi.d) + (c.n * r.d + (-r.n) * c.d) * xi.n * (r.d * xi.d)) * (c.d * xi.d) =
           c.n * xi.n * (r.d * xi.d * (c.d * r.d * xi.d))
    have hkill :
        r.n * xi.n * (c.d * r.d * xi.d) + (c.n * r.d + (-r.n) * c.d) * xi.n * (r.d * xi.d) =
        c.n * xi.n * (r.d * r.d * xi.d) := by
      rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
      have a1 : c.n * r.d * xi.n * (r.d * xi.d) = c.n * xi.n * (r.d * r.d * xi.d) := by ac_rfl
      have a2 : r.n * c.d * xi.n * (r.d * xi.d) = r.n * xi.n * (c.d * r.d * xi.d) := by ac_rfl
      rw [a1, a2]; omega
    rw [hkill]; ac_rfl
  exact q_le_trans _ _ _ hcomb (q_eqv_le _ _ hid)

theorem reduced_cost_z_free (c r : Q) (z : Int) (hz : z = 0 ∨ z = 1) :
    Q.le (Q.add (Q.mul r (Q.ofInt z)) (Q.min Q.zero (Q.sub c r))) (Q.mul c (Q.ofInt z)) := by
  rcases hz with h0 | h1
  · rw [h0]
    have e1 : Q.eqv (Q.add (Q.mul r (Q.ofInt 0)) (Q.min Q.zero (Q.sub c r))) (Q.min Q.zero (Q.sub c r)) := by
      have m0 : Q.eqv (Q.mul r (Q.ofInt 0)) Q.zero := q_mul_zero_right r
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ m0 (q_eqv_refl _)) (q_add_zero_left _)
    have e2 : Q.eqv Q.zero (Q.mul c (Q.ofInt 0)) := q_eqv_symm _ _ (q_mul_zero_right c)
    exact q_le_trans _ _ _ (q_eqv_le _ _ e1) (q_le_trans _ _ _ (q_min_le_left Q.zero (Q.sub c r)) (q_eqv_le _ _ e2))
  · rw [h1]
    have hle := q_add_le_add _ _ _ _ (q_le_refl (Q.mul r Q.one)) (q_min_le_right Q.zero (Q.sub c r))
    have hid : Q.eqv (Q.add (Q.mul r Q.one) (Q.sub c r)) (Q.mul c Q.one) := by
      unfold Q.eqv Q.add Q.mul Q.sub Q.neg Q.one
      change (r.n * 1 * (c.d * r.d) + (c.n * r.d + (-r.n) * c.d) * (r.d * 1)) * (c.d * 1) =
             c.n * 1 * (r.d * 1 * (c.d * r.d))
      simp only [Int.mul_one]
      have hkill : r.n * (c.d * r.d) + (c.n * r.d + (-r.n) * c.d) * r.d = c.n * (r.d * r.d) := by
        rw [Int.add_mul, Int.neg_mul, Int.neg_mul]
        have a1 : r.n * (c.d * r.d) = r.n * c.d * r.d := by ac_rfl
        have a2 : c.n * r.d * r.d = c.n * (r.d * r.d) := by ac_rfl
        omega
      rw [hkill]; ac_rfl
    exact q_le_trans _ _ _ hle (q_eqv_le _ _ hid)

theorem reduced_cost_z_fixed1 (c r : Q) (z : Int) (hz : z = 1) :
    Q.eqv (Q.add (Q.mul r (Q.ofInt z)) (Q.sub c r)) (Q.mul c (Q.ofInt z)) := by
  rw [hz]
  unfold Q.eqv Q.add Q.mul Q.sub Q.neg Q.ofInt
  change (r.n * 1 * (c.d * r.d) + (c.n * r.d + (-r.n) * c.d) * (r.d * 1)) * (c.d * 1) =
         c.n * 1 * (r.d * 1 * (c.d * r.d))
  simp only [Int.mul_one]
  have hkill : r.n * (c.d * r.d) + (c.n * r.d + (-r.n) * c.d) * r.d = c.n * (r.d * r.d) := by
    rw [Int.add_mul, Int.neg_mul, Int.neg_mul]
    have a1 : r.n * (c.d * r.d) = r.n * c.d * r.d := by ac_rfl
    have a2 : c.n * r.d * r.d = c.n * (r.d * r.d) := by ac_rfl
    omega
  rw [hkill]; ac_rfl

theorem reduced_cost_z_fixed0 (c r : Q) (z : Int) (hz : z = 0) :
    Q.eqv (Q.mul r (Q.ofInt z)) (Q.mul c (Q.ofInt z)) := by
  rw [hz]
  unfold Q.eqv Q.mul Q.ofInt; simp

theorem leaf_weak_duality_aggregate (inst : SVMInstance) (sol : SVMSolution)
    (rs rx rz : Nat → Q) (tot : Q) (F0 F1 : Nat → Bool)
    (hfeas : Feasible inst sol)
    (hF0 : ∀ i, i < inst.n → F0 i = true → sol.z i = 0)
    (hF1 : ∀ i, i < inst.n → F1 i = true → sol.z i = 1)
    (hrs : ∀ j, j < inst.n → Q.le (rs j) (inst.cs j))
    (hagg : Q.le tot
      (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
                    (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i))))
             (sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i)))))) :
    Q.le
      (Q.add (Q.add tot
                    (sumQ inst.n (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (rx i))))))
             (sumQ inst.n (fun i =>
               if F1 i then Q.sub (inst.cz i) (rz i)
               else if F0 i then Q.zero
               else Q.min Q.zero (Q.sub (inst.cz i) (rz i)))))
      (svmObj inst sol) := by
  rcases hfeas with ⟨hs_nn, _, hxi_bnd, hz_bin, _⟩
  have h1 : Q.le (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
                 (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) :=
    sumQ_le inst.n _ _ (fun j hj => reduced_cost_s_term (inst.cs j) (rs j) (sol.s j) (hs_nn j hj) (hrs j hj))
  have h2 : Q.le
      (Q.add (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i)))
             (sumQ inst.n (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (rx i))))))
      (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i))) := by
    have ha := q_eqv_symm _ _ (sumQ_add inst.n
      (fun i => Q.mul (rx i) (sol.xi i))
      (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (rx i)))))
    have hb := sumQ_le inst.n _ _ (fun i hi =>
      reduced_cost_xi_term (inst.cx i) (rx i) (sol.xi i) (hxi_bnd i hi).1 (hxi_bnd i hi).2)
    exact q_le_trans _ _ _ (q_eqv_le _ _ ha) hb
  have h3 : Q.le
      (Q.add (sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i))))
             (sumQ inst.n (fun i =>
               if F1 i then Q.sub (inst.cz i) (rz i)
               else if F0 i then Q.zero
               else Q.min Q.zero (Q.sub (inst.cz i) (rz i)))))
      (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i)))) := by
    have ha := q_eqv_symm _ _ (sumQ_add inst.n
      (fun i => Q.mul (rz i) (Q.ofInt (sol.z i)))
      (fun i =>
        if F1 i then Q.sub (inst.cz i) (rz i)
        else if F0 i then Q.zero
        else Q.min Q.zero (Q.sub (inst.cz i) (rz i))))
    have hb : Q.le
        (sumQ inst.n (fun i =>
          Q.add (Q.mul (rz i) (Q.ofInt (sol.z i)))
                (if F1 i then Q.sub (inst.cz i) (rz i)
                 else if F0 i then Q.zero
                 else Q.min Q.zero (Q.sub (inst.cz i) (rz i)))))
        (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i)))) := by
      apply sumQ_le
      intro i hi
      cases h1b : F1 i
      · cases h0b : F0 i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact reduced_cost_z_free (inst.cz i) (rz i) (sol.z i) (hz_bin i hi)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz0 := hF0 i hi h0b
          have e0 := q_add_zero_right (Q.mul (rz i) (Q.ofInt (sol.z i)))
          have e1 := reduced_cost_z_fixed0 (inst.cz i) (rz i) (sol.z i) hz0
          exact q_eqv_le _ _ (q_eqv_trans _ _ _ e0 e1)
      · simp only [↓reduceIte]
        have hz1 := hF1 i hi h1b
        exact q_eqv_le _ _ (reduced_cost_z_fixed1 (inst.cz i) (rz i) (sol.z i) hz1)
    exact q_le_trans _ _ _ (q_eqv_le _ _ ha) hb
  let S_s := sumQ inst.n (fun j => Q.mul (rs j) (sol.s j))
  let S_xi := sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i))
  let S_z := sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i)))
  let RC_xi := sumQ inst.n (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (rx i))))
  let RC_z := sumQ inst.n (fun i =>
    if F1 i then Q.sub (inst.cz i) (rz i)
    else if F0 i then Q.zero
    else Q.min Q.zero (Q.sub (inst.cz i) (rz i)))
  have stepA := q_add_le_add _ _ _ _ (q_add_le_add _ _ _ _ hagg (q_le_refl RC_xi)) (q_le_refl RC_z)
  have rearr : Q.eqv
      (Q.add (Q.add (Q.add (Q.add S_s S_xi) S_z) RC_xi) RC_z)
      (Q.add (Q.add S_s (Q.add S_xi RC_xi)) (Q.add S_z RC_z)) := by
    have p1 := q_add_assoc (Q.add S_s S_xi) S_z RC_xi
    have p2 := q_eqv_add _ _ _ _ (q_eqv_refl (Q.add S_s S_xi)) (q_add_comm S_z RC_xi)
    have p3 := q_eqv_symm _ _ (q_add_assoc (Q.add S_s S_xi) RC_xi S_z)
    have p4 := q_eqv_add _ _ _ _ (q_add_assoc S_s S_xi RC_xi) (q_eqv_refl S_z)
    have inner := q_eqv_trans _ _ _ p1 (q_eqv_trans _ _ _ p2 (q_eqv_trans _ _ _ p3 p4))
    have outer := q_eqv_add _ _ _ _ inner (q_eqv_refl RC_z)
    exact q_eqv_trans _ _ _ outer (q_add_assoc (Q.add S_s (Q.add S_xi RC_xi)) S_z RC_z)
  have stepB := q_add_le_add _ _ _ _ (q_add_le_add _ _ _ _ h1 h2) h3
  exact q_le_trans _ _ _ stepA (q_le_trans _ _ _ (q_eqv_le _ _ rearr) stepB)

/-! ### 4. Complete Binary Partition Tree Weak-Duality Induction -/

inductive ProofTree where
  | leaf (lb : Q)
  | branch (d : Disj) (left right : ProofTree)

def satisfiesPath (path : List (Disj × Bool)) (z : Nat → Int) : Prop :=
  match path with
  | [] => True
  | (d, isRight) :: rest =>
      (if isRight then holdsRight d z else holdsLeft d z) ∧ satisfiesPath rest z

def TreeValid (inst : SVMInstance) (path : List (Disj × Bool)) (t : ProofTree) (L : Q) : Prop :=
  match t with
  | ProofTree.leaf lb =>
      Q.le L lb ∧
      (∀ sol, Feasible inst sol → satisfiesPath path sol.z → Q.le lb (svmObj inst sol))
  | ProofTree.branch d l r =>
      disjInBounds inst.n d ∧
      TreeValid inst ((d, false) :: path) l L ∧
      TreeValid inst ((d, true) :: path) r L

theorem partition_tree_induction (inst : SVMInstance) (path : List (Disj × Bool))
    (t : ProofTree) (L : Q) (ht : TreeValid inst path t L)
    (sol : SVMSolution) (hfeas : Feasible inst sol) (hpath : satisfiesPath path sol.z) :
    Q.le L (svmObj inst sol) := by
  induction t generalizing path with
  | leaf lb =>
    rcases ht with ⟨hL, hleaf⟩
    exact q_le_trans L lb (svmObj inst sol) hL (hleaf sol hfeas hpath)
  | branch d l r ihl ihr =>
    rcases ht with ⟨hbd, htl, htr⟩
    have hbin : ∀ i, i < inst.n → sol.z i = 0 ∨ sol.z i = 1 := hfeas.2.2.2.1
    rcases branch_disjunction_complete inst.n d sol.z hbd hbin with hL | hR
    · exact ihl ((d, false) :: path) htl ⟨hL, hpath⟩
    · exact ihr ((d, true) :: path) htr ⟨hR, hpath⟩

theorem partition_tree_global_bound (inst : SVMInstance) (t : ProofTree) (L : Q)
    (ht : TreeValid inst [] t L) (sol : SVMSolution) (hfeas : Feasible inst sol) :
    Q.le L (svmObj inst sol) :=
  partition_tree_induction inst [] t L ht sol hfeas True.intro

/-! ### 4b. Rational Reciprocal, Kappa-Scaling, Cut/Branch Aggregation & Certificate Trees -/

def Q.inv (a : Q) (ha : 0 < a.n) : Q :=
  Q.mk a.d a.n ha

theorem q_inv_nonneg (a : Q) (ha : 0 < a.n) : Q.le Q.zero (Q.inv a ha) := by
  unfold Q.le Q.zero Q.inv
  have hd := a.hd
  simp only [Int.zero_mul, Int.mul_one]
  exact Int.le_of_lt hd

theorem q_inv_mul_le_of_le_mul (kappa r c : Q) (hk : 0 < kappa.n)
    (h : Q.le r (Q.mul kappa c)) : Q.le (Q.mul (Q.inv kappa hk) r) c := by
  unfold Q.le Q.mul Q.inv at *
  have h1 : (r.n * (kappa.d * c.d)) * kappa.n ≤ (kappa.n * c.n * r.d) * kappa.n :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)
  have h2 : (kappa.d * r.n * c.d) * kappa.n ≤ (c.n * (kappa.n * r.d)) * kappa.n := by
    have e1 : kappa.d * r.n * c.d * kappa.n = r.n * (kappa.d * c.d) * kappa.n := by ac_rfl
    have e2 : c.n * (kappa.n * r.d) * kappa.n = kappa.n * c.n * r.d * kappa.n := by ac_rfl
    rw [e1, e2]
    exact h1
  exact Int.le_of_mul_le_mul_right h2 hk

theorem leaf_weak_duality_scaled (inst : SVMInstance) (sol : SVMSolution)
    (rs rx rz : Nat → Q) (tot kappa : Q) (hk : 0 < kappa.n) (F0 F1 : Nat → Bool)
    (hfeas : Feasible inst sol)
    (hF0 : ∀ i, i < inst.n → F0 i = true → sol.z i = 0)
    (hF1 : ∀ i, i < inst.n → F1 i = true → sol.z i = 1)
    (hrs_kappa : ∀ j, j < inst.n → Q.le (rs j) (Q.mul kappa (inst.cs j)))
    (hagg : Q.le tot
      (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
                    (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i))))
             (sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i)))))) :
    Q.le
      (Q.add (Q.add (Q.mul (Q.inv kappa hk) tot)
                    (sumQ inst.n (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (Q.mul (Q.inv kappa hk) (rx i)))))))
             (sumQ inst.n (fun i =>
               if F1 i then Q.sub (inst.cz i) (Q.mul (Q.inv kappa hk) (rz i))
               else if F0 i then Q.zero
               else Q.min Q.zero (Q.sub (inst.cz i) (Q.mul (Q.inv kappa hk) (rz i))))))
      (svmObj inst sol) := by
  let invK := Q.inv kappa hk
  have hinv_nn : Q.le Q.zero invK := q_inv_nonneg kappa hk
  have hscaled_raw := q_mul_le_mul_left invK _ _ hinv_nn hagg
  have hdist : Q.eqv
      (Q.mul invK
        (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
                      (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i))))
               (sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i))))))
      (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (Q.mul invK (rs j)) (sol.s j)))
                    (sumQ inst.n (fun i => Q.mul (Q.mul invK (rx i)) (sol.xi i))))
             (sumQ inst.n (fun i => Q.mul (Q.mul invK (rz i)) (Q.ofInt (sol.z i))))) := by
    have d1 := q_mul_add_left invK
      (Q.add (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
             (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i))))
      (sumQ inst.n (fun i => Q.mul (rz i) (Q.ofInt (sol.z i))))
    have d2 := q_mul_add_left invK
      (sumQ inst.n (fun j => Q.mul (rs j) (sol.s j)))
      (sumQ inst.n (fun i => Q.mul (rx i) (sol.xi i)))
    have push : ∀ (f g : Nat → Q),
        Q.eqv (Q.mul invK (sumQ inst.n (fun k => Q.mul (f k) (g k))))
              (sumQ inst.n (fun k => Q.mul (Q.mul invK (f k)) (g k))) := by
      intro f g
      have p1 := q_eqv_symm _ _ (sumQ_mul_left inst.n invK (fun k => Q.mul (f k) (g k)))
      have p2 : Q.eqv (sumQ inst.n (fun k => Q.mul invK (Q.mul (f k) (g k))))
                      (sumQ inst.n (fun k => Q.mul (Q.mul invK (f k)) (g k))) := by
        have hl := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_assoc invK (f k) (g k))))
        have hr := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_mul_assoc invK (f k) (g k)))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_trans _ _ _ p1 p2
    exact q_eqv_trans _ _ _ d1
      (q_eqv_add _ _ _ _
        (q_eqv_trans _ _ _ d2 (q_eqv_add _ _ _ _ (push rs sol.s) (push rx sol.xi)))
        (push rz (fun i => Q.ofInt (sol.z i))))
  have hagg_sc := q_le_trans _ _ _ hscaled_raw (q_eqv_le _ _ hdist)
  have hrs_sc : ∀ j, j < inst.n → Q.le (Q.mul invK (rs j)) (inst.cs j) :=
    fun j hj => q_inv_mul_le_of_le_mul kappa (rs j) (inst.cs j) hk (hrs_kappa j hj)
  exact leaf_weak_duality_aggregate inst sol
    (fun j => Q.mul invK (rs j))
    (fun i => Q.mul invK (rx i))
    (fun i => Q.mul invK (rz i))
    (Q.mul invK tot) F0 F1 hfeas hF0 hF1 hrs_sc hagg_sc

structure BranchRow where
  S : List Nat
  sgn : Int
  rhs : Int

def BranchRowSat (br : BranchRow) (z : Nat → Int) : Prop :=
  br.rhs ≤ br.sgn * listSumInt z br.S

def countIn (S : List Nat) (i : Nat) : Int :=
  match S with
  | [] => 0
  | a :: rest => (if i = a then 1 else 0) + countIn rest i

theorem sumQ_zero_all (n : Nat) : Q.eqv (sumQ n (fun _ => Q.zero)) Q.zero := by
  induction n with
  | zero => exact q_eqv_refl Q.zero
  | succ k ih =>
    unfold sumQ
    exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ ih (q_eqv_refl Q.zero)) (q_add_zero_right Q.zero)

theorem sumQ_single (n a : Nat) (v : Q) (ha : a < n) :
    Q.eqv (sumQ n (fun i => if i = a then v else Q.zero)) v := by
  induction n with
  | zero => cases ha
  | succ k ih =>
    unfold sumQ
    cases Nat.decEq k a with
    | isTrue hka =>
      subst hka
      have hz : Q.eqv (sumQ k (fun i => if i = k then v else Q.zero)) Q.zero := by
        have h1 : Q.eqv (sumQ k (fun i => if i = k then v else Q.zero)) (sumQ k (fun _ => Q.zero)) := by
          have hl := sumQ_le k (fun i => if i = k then v else Q.zero) (fun _ => Q.zero) (fun i hi => by
            have hne : i ≠ k := by omega
            simp [hne, q_le_refl])
          have hr := sumQ_le k (fun _ => Q.zero) (fun i => if i = k then v else Q.zero) (fun i hi => by
            have hne : i ≠ k := by omega
            simp [hne, q_le_refl])
          unfold Q.le Q.eqv at *; omega
        exact q_eqv_trans _ _ _ h1 (sumQ_zero_all k)
      have hterm : ((fun i => if i = k then v else Q.zero) k) = v := by simp
      rw [hterm]
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ hz (q_eqv_refl v)) (q_add_zero_left v)
    | isFalse hka =>
      have hak : a < k := by omega
      have hterm : ((fun i => if i = a then v else Q.zero) k) = Q.zero := by simp [hka]
      rw [hterm]
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (ih hak) (q_eqv_refl Q.zero)) (q_add_zero_right v)

theorem listSumInt_eq_sumQ_countIn (n : Nat) (z : Nat → Int) (S : List Nat)
    (hS : ∀ i, i ∈ S → i < n) :
    Q.eqv (Q.ofInt (listSumInt z S))
          (sumQ n (fun i => Q.mul (Q.ofInt (countIn S i)) (Q.ofInt (z i)))) := by
  induction S with
  | nil =>
    unfold listSumInt
    have h0 : Q.eqv (sumQ n (fun i => Q.mul (Q.ofInt (countIn [] i)) (Q.ofInt (z i)))) (sumQ n (fun _ => Q.zero)) := by
      have hl := sumQ_le n (fun i => Q.mul (Q.ofInt (countIn [] i)) (Q.ofInt (z i))) (fun _ => Q.zero) (fun i _ => by
        unfold countIn Q.mul Q.ofInt Q.zero Q.le; simp only [Int.zero_mul, Int.mul_one]; exact Int.le_refl 0)
      have hr := sumQ_le n (fun _ => Q.zero) (fun i => Q.mul (Q.ofInt (countIn [] i)) (Q.ofInt (z i))) (fun i _ => by
        unfold countIn Q.mul Q.ofInt Q.zero Q.le; simp only [Int.zero_mul, Int.mul_one]; exact Int.le_refl 0)
      unfold Q.le Q.eqv at *; omega
    exact q_eqv_symm _ _ (q_eqv_trans _ _ _ h0 (sumQ_zero_all n))
  | cons a rest ih =>
    have ha : a < n := hS a (List.Mem.head rest)
    have hrest := ih (fun i hi => hS i (List.Mem.tail a hi))
    have hstep : Q.eqv (Q.ofInt (listSumInt z (a :: rest)))
                       (Q.add (Q.ofInt (z a)) (Q.ofInt (listSumInt z rest))) := by
      simp only [listSumInt, Q.ofInt, Q.add, Q.eqv, Int.mul_one]
    have h1 := sumQ_single n a (Q.ofInt (z a)) ha
    have h1' : Q.eqv (Q.ofInt (z a))
        (sumQ n (fun i => Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i)))) := by
      have hterm : Q.eqv (sumQ n (fun i => if i = a then Q.ofInt (z a) else Q.zero))
                         (sumQ n (fun i => Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i)))) := by
        have hp : ∀ i, Q.eqv (if i = a then Q.ofInt (z a) else Q.zero)
                             (Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i))) := by
          intro i
          split
          · next heq =>
            subst heq
            unfold Q.eqv Q.mul Q.ofInt; simp only [Int.one_mul, Int.mul_one]
          · next hne =>
            unfold Q.eqv Q.mul Q.ofInt Q.zero; simp only [Int.zero_mul, Int.mul_one]
        have hl := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (hp i))
        have hr := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (hp i)))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_trans _ _ _ (q_eqv_symm _ _ h1) hterm
    have hcomb := q_eqv_trans _ _ _ hstep (q_eqv_add _ _ _ _ h1' hrest)
    have hmerge := q_eqv_symm _ _ (sumQ_add n
      (fun i => Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i)))
      (fun i => Q.mul (Q.ofInt (countIn rest i)) (Q.ofInt (z i))))
    have hpoint : Q.eqv
        (sumQ n (fun i => Q.add (Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i)))
                                (Q.mul (Q.ofInt (countIn rest i)) (Q.ofInt (z i)))))
        (sumQ n (fun i => Q.mul (Q.ofInt (countIn (a :: rest) i)) (Q.ofInt (z i)))) := by
      have hp : ∀ i, Q.eqv
          (Q.add (Q.mul (Q.ofInt (if i = a then 1 else 0)) (Q.ofInt (z i)))
                 (Q.mul (Q.ofInt (countIn rest i)) (Q.ofInt (z i))))
          (Q.mul (Q.ofInt (countIn (a :: rest) i)) (Q.ofInt (z i))) := by
        intro i
        simp only [countIn, Q.eqv, Q.add, Q.mul, Q.ofInt, Int.mul_one]
        rw [Int.add_mul]
      have hl := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (hp i))
      have hr := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (hp i)))
      unfold Q.le Q.eqv at *; omega
    exact q_eqv_trans _ _ _ hcomb (q_eqv_trans _ _ _ hmerge hpoint)

theorem branch_row_sound (n : Nat) (br : BranchRow) (z : Nat → Int)
    (hS : ∀ i, i ∈ br.S → i < n) (hsat : BranchRowSat br z) :
    Q.le (Q.ofInt br.rhs)
         (sumQ n (fun i => Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i)))) := by
  have h1 : Q.le (Q.ofInt br.rhs) (Q.mul (Q.ofInt br.sgn) (Q.ofInt (listSumInt z br.S))) := by
    unfold BranchRowSat at hsat
    unfold Q.le Q.ofInt Q.mul
    simp only [Int.mul_one]
    exact hsat
  have h2 := listSumInt_eq_sumQ_countIn n z br.S hS
  have h3 : Q.eqv (Q.mul (Q.ofInt br.sgn) (Q.ofInt (listSumInt z br.S)))
                  (Q.mul (Q.ofInt br.sgn) (sumQ n (fun i => Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i))))) := by
    have e1 : Q.eqv (Q.mul (Q.ofInt br.sgn) (Q.ofInt (listSumInt z br.S)))
                    (Q.mul (Q.ofInt (listSumInt z br.S)) (Q.ofInt br.sgn)) := by
      unfold Q.eqv Q.mul; change _ * _ * (_ * _) = _ * _ * (_ * _); ac_rfl
    have e2 := q_eqv_mul_right _ _ (Q.ofInt br.sgn) h2
    have e3 : Q.eqv (Q.mul (sumQ n (fun i => Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i)))) (Q.ofInt br.sgn))
                    (Q.mul (Q.ofInt br.sgn) (sumQ n (fun i => Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i))))) := by
      unfold Q.eqv Q.mul; change _ * _ * (_ * _) = _ * _ * (_ * _); ac_rfl
    exact q_eqv_trans _ _ _ e1 (q_eqv_trans _ _ _ e2 e3)
  have h4 := q_eqv_symm _ _ (sumQ_mul_left n (Q.ofInt br.sgn) (fun i => Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i))))
  have h5 : Q.eqv (sumQ n (fun i => Q.mul (Q.ofInt br.sgn) (Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i)))))
                  (sumQ n (fun i => Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i)))) := by
    have hp : ∀ i, Q.eqv (Q.mul (Q.ofInt br.sgn) (Q.mul (Q.ofInt (countIn br.S i)) (Q.ofInt (z i))))
                         (Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i))) := by
      intro i; unfold Q.eqv Q.mul Q.ofInt; simp only [Int.mul_one]; rw [Int.mul_assoc]
    have hl := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (hp i))
    have hr := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (hp i)))
    unfold Q.le Q.eqv at *; omega
  exact q_le_trans _ _ _ h1 (q_eqv_le _ _ (q_eqv_trans _ _ _ h3 (q_eqv_trans _ _ _ h4 h5)))

def aggCutRs (inst : SVMInstance) : List (Q × OneFoldCut) → Nat → Q
  | [], _ => Q.zero
  | (m, c) :: rest, j => Q.add (Q.mul m (Q.abs (cutGrad inst c j))) (aggCutRs inst rest j)

def aggCutRx : List (Q × OneFoldCut) → Nat → Q
  | [], _ => Q.zero
  | (m, c) :: rest, i => Q.add (Q.mul m (c.lam i)) (aggCutRx rest i)

def aggCutRz (inst : SVMInstance) : List (Q × OneFoldCut) → Nat → Q
  | [], _ => Q.zero
  | (m, c) :: rest, i => Q.add (Q.mul m (cutZCoeff inst c i)) (aggCutRz inst rest i)

def aggCutTau : List (Q × OneFoldCut) → Q
  | [] => Q.zero
  | (m, _) :: rest => Q.add m (aggCutTau rest)

def aggBrRz : List (Q × BranchRow) → Nat → Q
  | [], _ => Q.zero
  | (m, br) :: rest, i => Q.add (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i)

def aggBrTau : List (Q × BranchRow) → Q
  | [] => Q.zero
  | (m, br) :: rest => Q.add (Q.mul m (Q.ofInt br.rhs)) (aggBrTau rest)

def aggRz (inst : SVMInstance) (cuts : List (Q × OneFoldCut)) (brows : List (Q × BranchRow)) (i : Nat) : Q :=
  Q.add (aggCutRz inst cuts i) (aggBrRz brows i)

def aggTau (cuts : List (Q × OneFoldCut)) (brows : List (Q × BranchRow)) : Q :=
  Q.add (aggCutTau cuts) (aggBrTau brows)

theorem agg_cuts_sound (inst : SVMInstance) (sol : SVMSolution)
    (cuts : List (Q × OneFoldCut))
    (hM : Q.le Q.zero inst.bigM)
    (hfeas : Feasible inst sol)
    (hcuts : ∀ mc, mc ∈ cuts → Q.le Q.zero mc.1 ∧ ValidOneFold inst mc.2) :
    Q.le (aggCutTau cuts)
      (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (aggCutRs inst cuts j) (sol.s j)))
                    (sumQ inst.n (fun i => Q.mul (aggCutRx cuts i) (sol.xi i))))
             (sumQ inst.n (fun i => Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i))))) := by
  induction cuts with
  | nil =>
    unfold aggCutTau aggCutRs aggCutRx aggCutRz
    have h0 : ∀ (g : Nat → Q), Q.eqv Q.zero (sumQ inst.n (fun k => Q.mul Q.zero (g k))) := by
      intro g
      have hz : Q.eqv (sumQ inst.n (fun k => Q.mul Q.zero (g k))) (sumQ inst.n (fun _ => Q.zero)) := by
        have hl := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_mul_zero_left (g k)))
        have hr := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_zero_left (g k))))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_symm _ _ (q_eqv_trans _ _ _ hz (sumQ_zero_all inst.n))
    have h1 := q_add_le_add _ _ _ _ (q_eqv_le _ _ (h0 sol.s)) (q_eqv_le _ _ (h0 sol.xi))
    have h2 := q_add_le_add _ _ _ _ h1 (q_eqv_le _ _ (h0 (fun i => Q.ofInt (sol.z i))))
    have hz0 : Q.eqv Q.zero (Q.add (Q.add Q.zero Q.zero) Q.zero) := by unfold Q.eqv Q.add Q.zero; simp
    exact q_le_trans _ _ _ (q_eqv_le _ _ hz0) h2
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    have hmc := hcuts (m, c) (List.Mem.head rest)
    have hrest := ih (fun x hx => hcuts x (List.Mem.tail (m, c) hx))
    have hcut_one := one_fold_cut_sound inst c sol hM hfeas hmc.2
    have hm_cut : Q.le m (Q.mul m (cutLHS inst c sol)) := by
      have hm1 := q_mul_le_mul_left m Q.one (cutLHS inst c sol) hmc.1 hcut_one
      exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_one_right m))) hm1
    have hdist_m : Q.eqv (Q.mul m (cutLHS inst c sol))
        (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (Q.mul m (Q.abs (cutGrad inst c j))) (sol.s j)))
                      (sumQ inst.n (fun i => Q.mul (Q.mul m (c.lam i)) (sol.xi i))))
               (sumQ inst.n (fun i => Q.mul (Q.mul m (cutZCoeff inst c i)) (Q.ofInt (sol.z i))))) := by
      unfold cutLHS
      have d1 := q_mul_add_left m
        (Q.add (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst c j)) (sol.s j)))
               (sumQ inst.n (fun i => Q.mul (c.lam i) (sol.xi i))))
        (sumQ inst.n (fun i => Q.mul (cutZCoeff inst c i) (Q.ofInt (sol.z i))))
      have d2 := q_mul_add_left m
        (sumQ inst.n (fun j => Q.mul (Q.abs (cutGrad inst c j)) (sol.s j)))
        (sumQ inst.n (fun i => Q.mul (c.lam i) (sol.xi i)))
      have push : ∀ (f g : Nat → Q),
          Q.eqv (Q.mul m (sumQ inst.n (fun k => Q.mul (f k) (g k))))
                (sumQ inst.n (fun k => Q.mul (Q.mul m (f k)) (g k))) := by
        intro f g
        have p1 := q_eqv_symm _ _ (sumQ_mul_left inst.n m (fun k => Q.mul (f k) (g k)))
        have p2 : Q.eqv (sumQ inst.n (fun k => Q.mul m (Q.mul (f k) (g k))))
                        (sumQ inst.n (fun k => Q.mul (Q.mul m (f k)) (g k))) := by
          have hl := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_assoc m (f k) (g k))))
          have hr := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_mul_assoc m (f k) (g k)))
          unfold Q.le Q.eqv at *; omega
        exact q_eqv_trans _ _ _ p1 p2
      exact q_eqv_trans _ _ _ d1
        (q_eqv_add _ _ _ _
          (q_eqv_trans _ _ _ d2 (q_eqv_add _ _ _ _ (push (fun j => Q.abs (cutGrad inst c j)) sol.s) (push c.lam sol.xi)))
          (push (cutZCoeff inst c) (fun i => Q.ofInt (sol.z i))))
    have hhead := q_le_trans _ _ _ hm_cut (q_eqv_le _ _ hdist_m)
    have hadd := q_add_le_add _ _ _ _ hhead hrest
    have combine_sum : ∀ (f1 f2 g : Nat → Q),
        Q.eqv (Q.add (sumQ inst.n (fun k => Q.mul (f1 k) (g k)))
                     (sumQ inst.n (fun k => Q.mul (f2 k) (g k))))
              (sumQ inst.n (fun k => Q.mul (Q.add (f1 k) (f2 k)) (g k))) := by
      intro f1 f2 g
      have p1 := q_eqv_symm _ _ (sumQ_add inst.n (fun k => Q.mul (f1 k) (g k)) (fun k => Q.mul (f2 k) (g k)))
      have p2 : Q.eqv (sumQ inst.n (fun k => Q.add (Q.mul (f1 k) (g k)) (Q.mul (f2 k) (g k))))
                      (sumQ inst.n (fun k => Q.mul (Q.add (f1 k) (f2 k)) (g k))) := by
        have hl := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_add_right (f1 k) (f2 k) (g k))))
        have hr := sumQ_le inst.n _ _ (fun k _ => q_eqv_le _ _ (q_mul_add_right (f1 k) (f2 k) (g k)))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_trans _ _ _ p1 p2
    have hrearr : ∀ (a1 b1 c1 a2 b2 c2 : Q),
        Q.eqv (Q.add (Q.add (Q.add a1 b1) c1) (Q.add (Q.add a2 b2) c2))
              (Q.add (Q.add (Q.add a1 a2) (Q.add b1 b2)) (Q.add c1 c2)) := by
      intro a1 b1 c1 a2 b2 c2
      have pair4 : ∀ (w x y z : Q),
          Q.eqv (Q.add (Q.add w x) (Q.add y z)) (Q.add (Q.add w y) (Q.add x z)) := by
        intro w x y z
        have s1 := q_add_assoc w x (Q.add y z)
        have s2 := q_eqv_add _ _ _ _ (q_eqv_refl w) (q_eqv_symm _ _ (q_add_assoc x y z))
        have s3 := q_eqv_add _ _ _ _ (q_eqv_refl w) (q_eqv_add _ _ _ _ (q_add_comm x y) (q_eqv_refl z))
        have s4 := q_eqv_add _ _ _ _ (q_eqv_refl w) (q_add_assoc y x z)
        have s5 := q_eqv_symm _ _ (q_add_assoc w y (Q.add x z))
        exact q_eqv_trans _ _ _ s1 (q_eqv_trans _ _ _ s2 (q_eqv_trans _ _ _ s3 (q_eqv_trans _ _ _ s4 s5)))
      exact q_eqv_trans _ _ _ (pair4 (Q.add a1 b1) c1 (Q.add a2 b2) c2)
        (q_eqv_add _ _ _ _ (pair4 a1 b1 a2 b2) (q_eqv_refl (Q.add c1 c2)))
    have hmerge := q_eqv_trans _ _ _ (hrearr _ _ _ _ _ _)
      (q_eqv_add _ _ _ _
        (q_eqv_add _ _ _ _
          (combine_sum (fun j => Q.mul m (Q.abs (cutGrad inst c j))) (aggCutRs inst rest) sol.s)
          (combine_sum (fun i => Q.mul m (c.lam i)) (aggCutRx rest) sol.xi))
        (combine_sum (fun i => Q.mul m (cutZCoeff inst c i)) (aggCutRz inst rest) (fun i => Q.ofInt (sol.z i))))
    exact q_le_trans _ _ _ hadd (q_eqv_le _ _ hmerge)

theorem agg_brows_sound (n : Nat) (z : Nat → Int) (brows : List (Q × BranchRow))
    (hbrows : ∀ mb, mb ∈ brows → Q.le Q.zero mb.1 ∧ (∀ i, i ∈ mb.2.S → i < n) ∧ BranchRowSat mb.2 z) :
    Q.le (aggBrTau brows)
         (sumQ n (fun i => Q.mul (aggBrRz brows i) (Q.ofInt (z i)))) := by
  induction brows with
  | nil =>
    unfold aggBrTau aggBrRz
    have hz : Q.eqv (sumQ n (fun i => Q.mul Q.zero (Q.ofInt (z i)))) (sumQ n (fun _ => Q.zero)) := by
      have hl := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (q_mul_zero_left (Q.ofInt (z i))))
      have hr := sumQ_le n _ _ (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_zero_left (Q.ofInt (z i)))))
      unfold Q.le Q.eqv at *; omega
    exact q_eqv_le _ _ (q_eqv_symm _ _ (q_eqv_trans _ _ _ hz (sumQ_zero_all n)))
  | cons mb rest ih =>
    rcases mb with ⟨m, br⟩
    have hmb := hbrows (m, br) (List.Mem.head rest)
    have hrest := ih (fun x hx => hbrows x (List.Mem.tail (m, br) hx))
    have hbr := branch_row_sound n br z hmb.2.1 hmb.2.2
    have hm_br := q_mul_le_mul_left m _ _ hmb.1 hbr
    have hpush : Q.eqv (Q.mul m (sumQ n (fun i => Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i)))))
                       (sumQ n (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))) := by
      have p1 := q_eqv_symm _ _ (sumQ_mul_left n m (fun i => Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i))))
      have p2 : Q.eqv (sumQ n (fun i => Q.mul m (Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i)))))
                      (sumQ n (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))) := by
        have hl := sumQ_le n
          (fun i => Q.mul m (Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i))))
          (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
          (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_assoc m (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i)))))
        have hr := sumQ_le n
          (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
          (fun i => Q.mul m (Q.mul (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i))))
          (fun i _ => q_eqv_le _ _ (q_mul_assoc m (Q.ofInt (br.sgn * countIn br.S i)) (Q.ofInt (z i))))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_trans _ _ _ p1 p2
    have hhead := q_le_trans _ _ _ hm_br (q_eqv_le _ _ hpush)
    have hadd := q_add_le_add _ _ _ _ hhead hrest
    have hmerge : Q.eqv
        (Q.add (sumQ n (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i))))
               (sumQ n (fun i => Q.mul (aggBrRz rest i) (Q.ofInt (z i)))))
        (sumQ n (fun i => Q.mul (Q.add (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i)) (Q.ofInt (z i)))) := by
      have p1 := q_eqv_symm _ _ (sumQ_add n
        (fun i => Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
        (fun i => Q.mul (aggBrRz rest i) (Q.ofInt (z i))))
      have p2 : Q.eqv
          (sumQ n (fun i => Q.add (Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
                                  (Q.mul (aggBrRz rest i) (Q.ofInt (z i)))))
          (sumQ n (fun i => Q.mul (Q.add (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i)) (Q.ofInt (z i)))) := by
        have hl := sumQ_le n
          (fun i => Q.add (Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
                          (Q.mul (aggBrRz rest i) (Q.ofInt (z i))))
          (fun i => Q.mul (Q.add (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i)) (Q.ofInt (z i)))
          (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_add_right (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i) (Q.ofInt (z i)))))
        have hr := sumQ_le n
          (fun i => Q.mul (Q.add (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i)) (Q.ofInt (z i)))
          (fun i => Q.add (Q.mul (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (Q.ofInt (z i)))
                          (Q.mul (aggBrRz rest i) (Q.ofInt (z i))))
          (fun i _ => q_eqv_le _ _ (q_mul_add_right (Q.mul m (Q.ofInt (br.sgn * countIn br.S i))) (aggBrRz rest i) (Q.ofInt (z i))))
        unfold Q.le Q.eqv at *; omega
      exact q_eqv_trans _ _ _ p1 p2
    exact q_le_trans _ _ _ hadd (q_eqv_le _ _ hmerge)

theorem agg_cuts_and_branch_rows_sound (inst : SVMInstance) (sol : SVMSolution)
    (cuts : List (Q × OneFoldCut)) (brows : List (Q × BranchRow))
    (hM : Q.le Q.zero inst.bigM)
    (hfeas : Feasible inst sol)
    (hcuts : ∀ mc, mc ∈ cuts → Q.le Q.zero mc.1 ∧ ValidOneFold inst mc.2)
    (hbrows : ∀ mb, mb ∈ brows → Q.le Q.zero mb.1 ∧ (∀ i, i ∈ mb.2.S → i < inst.n) ∧ BranchRowSat mb.2 sol.z) :
    Q.le (aggTau cuts brows)
      (Q.add (Q.add (sumQ inst.n (fun j => Q.mul (aggCutRs inst cuts j) (sol.s j)))
                    (sumQ inst.n (fun i => Q.mul (aggCutRx cuts i) (sol.xi i))))
             (sumQ inst.n (fun i => Q.mul (aggRz inst cuts brows i) (Q.ofInt (sol.z i))))) := by
  have hc := agg_cuts_sound inst sol cuts hM hfeas hcuts
  have hb := agg_brows_sound inst.n sol.z brows hbrows
  have hadd := q_add_le_add _ _ _ _ hc hb
  have hassoc := q_add_assoc
    (Q.add (sumQ inst.n (fun j => Q.mul (aggCutRs inst cuts j) (sol.s j)))
           (sumQ inst.n (fun i => Q.mul (aggCutRx cuts i) (sol.xi i))))
    (sumQ inst.n (fun i => Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i))))
    (sumQ inst.n (fun i => Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i))))
  have hsumz : Q.eqv
      (Q.add (sumQ inst.n (fun i => Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i))))
             (sumQ inst.n (fun i => Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i)))))
      (sumQ inst.n (fun i => Q.mul (aggRz inst cuts brows i) (Q.ofInt (sol.z i)))) := by
    have p1 := q_eqv_symm _ _ (sumQ_add inst.n
      (fun i => Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i)))
      (fun i => Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i))))
    have p2 : Q.eqv
        (sumQ inst.n (fun i => Q.add (Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i)))
                                     (Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i)))))
        (sumQ inst.n (fun i => Q.mul (aggRz inst cuts brows i) (Q.ofInt (sol.z i)))) := by
      have hl := sumQ_le inst.n
        (fun i => Q.add (Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i)))
                        (Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i))))
        (fun i => Q.mul (aggRz inst cuts brows i) (Q.ofInt (sol.z i)))
        (fun i _ => q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_add_right (aggCutRz inst cuts i) (aggBrRz brows i) (Q.ofInt (sol.z i)))))
      have hr := sumQ_le inst.n
        (fun i => Q.mul (aggRz inst cuts brows i) (Q.ofInt (sol.z i)))
        (fun i => Q.add (Q.mul (aggCutRz inst cuts i) (Q.ofInt (sol.z i)))
                        (Q.mul (aggBrRz brows i) (Q.ofInt (sol.z i))))
        (fun i _ => q_eqv_le _ _ (q_mul_add_right (aggCutRz inst cuts i) (aggBrRz brows i) (Q.ofInt (sol.z i))))
      unfold Q.le Q.eqv at *; omega
    exact q_eqv_trans _ _ _ p1 p2
  exact q_le_trans _ _ _ hadd (q_eqv_le _ _ (q_eqv_trans _ _ _ hassoc (q_eqv_add _ _ _ _ (q_eqv_refl _) hsumz)))

structure LeafCert where
  F0 : Nat → Bool
  F1 : Nat → Bool
  cuts : List (Q × OneFoldCut)
  brows : List (Q × BranchRow)
  kappa : Q
  hk : 0 < kappa.n

def leafBound (inst : SVMInstance) (lc : LeafCert) : Q :=
  let invK := Q.inv lc.kappa lc.hk
  Q.add (Q.add (Q.mul invK (aggTau lc.cuts lc.brows))
               (sumQ inst.n (fun i => Q.mul Q.two (Q.min Q.zero (Q.sub (inst.cx i) (Q.mul invK (aggCutRx lc.cuts i)))))))
        (sumQ inst.n (fun i =>
          if lc.F1 i then Q.sub (inst.cz i) (Q.mul invK (aggRz inst lc.cuts lc.brows i))
          else if lc.F0 i then Q.zero
          else Q.min Q.zero (Q.sub (inst.cz i) (Q.mul invK (aggRz inst lc.cuts lc.brows i)))))

def LeafCertValid (inst : SVMInstance) (path : List (Disj × Bool)) (lc : LeafCert) : Prop :=
  (∀ i, i < inst.n → lc.F0 i = true → ∀ z, satisfiesPath path z → z i = 0) ∧
  (∀ i, i < inst.n → lc.F1 i = true → ∀ z, satisfiesPath path z → z i = 1) ∧
  (∀ mc, mc ∈ lc.cuts → Q.le Q.zero mc.1 ∧ ValidOneFold inst mc.2) ∧
  (∀ mb, mb ∈ lc.brows → Q.le Q.zero mb.1 ∧ (∀ i, i ∈ mb.2.S → i < inst.n) ∧ (∀ z, satisfiesPath path z → BranchRowSat mb.2 z)) ∧
  (∀ j, j < inst.n → Q.le (aggCutRs inst lc.cuts j) (Q.mul lc.kappa (inst.cs j)))

theorem leaf_cert_sound (inst : SVMInstance) (path : List (Disj × Bool))
    (lc : LeafCert) (sol : SVMSolution)
    (hM : Q.le Q.zero inst.bigM)
    (hlc : LeafCertValid inst path lc)
    (hfeas : Feasible inst sol) (hpath : satisfiesPath path sol.z) :
    Q.le (leafBound inst lc) (svmObj inst sol) := by
  rcases hlc with ⟨hF0p, hF1p, hcuts, hbrows, hrs_k⟩
  have hagg := agg_cuts_and_branch_rows_sound inst sol lc.cuts lc.brows hM hfeas hcuts
    (fun mb hmb => ⟨(hbrows mb hmb).1, (hbrows mb hmb).2.1, (hbrows mb hmb).2.2 sol.z hpath⟩)
  exact leaf_weak_duality_scaled inst sol
    (aggCutRs inst lc.cuts) (aggCutRx lc.cuts) (aggRz inst lc.cuts lc.brows)
    (aggTau lc.cuts lc.brows) lc.kappa lc.hk lc.F0 lc.F1
    hfeas
    (fun i hi h0 => hF0p i hi h0 sol.z hpath)
    (fun i hi h1 => hF1p i hi h1 sol.z hpath)
    hrs_k hagg

theorem leaf_cert_to_tree_valid (inst : SVMInstance) (path : List (Disj × Bool))
    (lc : LeafCert) (L : Q)
    (hM : Q.le Q.zero inst.bigM)
    (hlc : LeafCertValid inst path lc)
    (hL : Q.le L (leafBound inst lc)) :
    TreeValid inst path (ProofTree.leaf (leafBound inst lc)) L :=
  ⟨hL, fun sol hfeas hpath => leaf_cert_sound inst path lc sol hM hlc hfeas hpath⟩

theorem disj_branch_row_sat_set0_right (S : List Nat) (z : Nat → Int)
    (h : holdsRight (Disj.set0 S) z) : BranchRowSat (BranchRow.mk S 1 1) z := by
  dsimp [BranchRowSat, holdsRight] at *; omega

theorem disj_branch_row_sat_set1_left (S : List Nat) (z : Nat → Int)
    (h : holdsLeft (Disj.set1 S) z) : BranchRowSat (BranchRow.mk S (-1) (-(listLenInt S - 1))) z := by
  dsimp [BranchRowSat, holdsLeft] at *; omega

theorem disj_branch_row_sat_setk_left (S : List Nat) (k : Int) (z : Nat → Int)
    (h : holdsLeft (Disj.setk S k) z) : BranchRowSat (BranchRow.mk S (-1) (-k)) z := by
  dsimp [BranchRowSat, holdsLeft] at *; omega

theorem disj_branch_row_sat_setk_right (S : List Nat) (k : Int) (z : Nat → Int)
    (h : holdsRight (Disj.setk S k) z) : BranchRowSat (BranchRow.mk S 1 (k + 1)) z := by
  dsimp [BranchRowSat, holdsRight] at *; omega

inductive CertTree where
  | leaf (lc : LeafCert)
  | branch (d : Disj) (left right : CertTree)

def certToProofTree (inst : SVMInstance) : CertTree → ProofTree
  | CertTree.leaf lc => ProofTree.leaf (leafBound inst lc)
  | CertTree.branch d l r => ProofTree.branch d (certToProofTree inst l) (certToProofTree inst r)

def CertTreeValid (inst : SVMInstance) (path : List (Disj × Bool)) (ct : CertTree) (L : Q) : Prop :=
  match ct with
  | CertTree.leaf lc => LeafCertValid inst path lc ∧ Q.le L (leafBound inst lc)
  | CertTree.branch d l r =>
      disjInBounds inst.n d ∧
      CertTreeValid inst ((d, false) :: path) l L ∧
      CertTreeValid inst ((d, true) :: path) r L

theorem cert_tree_to_tree_valid (inst : SVMInstance) (path : List (Disj × Bool))
    (ct : CertTree) (L : Q) (hM : Q.le Q.zero inst.bigM)
    (hct : CertTreeValid inst path ct L) :
    TreeValid inst path (certToProofTree inst ct) L := by
  induction ct generalizing path with
  | leaf lc =>
    exact leaf_cert_to_tree_valid inst path lc L hM hct.1 hct.2
  | branch d l r ihl ihr =>
    exact ⟨hct.1, ihl ((d, false) :: path) hct.2.1, ihr ((d, true) :: path) hct.2.2⟩

theorem cert_tree_global_bound (inst : SVMInstance) (ct : CertTree) (L : Q)
    (hM : Q.le Q.zero inst.bigM) (hct : CertTreeValid inst [] ct L)
    (sol : SVMSolution) (hfeas : Feasible inst sol) :
    Q.le L (svmObj inst sol) :=
  partition_tree_global_bound inst (certToProofTree inst ct) L
    (cert_tree_to_tree_valid inst [] ct L hM hct) sol hfeas

/-! ### 5. Concrete 1-Split Branching Tree Witness & Negative JunkModel Refutation -/

def toyInst : SVMInstance :=
  SVMInstance.mk
    2
    (fun i => if i = 0 then Q.one else Q.neg Q.one)
    (fun _ _ => Q.zero)
    (fun _ => Q.one)
    (fun _ => Q.one)
    (fun _ => Q.two)
    (Q.ofInt 100)

def toySol : SVMSolution :=
  SVMSolution.mk
    (fun _ => Q.zero)
    (fun _ => Q.zero)
    Q.zero
    (fun _ => Q.one)
    (fun _ => 0)

def toySolRight : SVMSolution :=
  SVMSolution.mk
    (fun _ => Q.zero)
    (fun _ => Q.zero)
    (Q.neg Q.one)
    (fun _ => Q.zero)
    (fun i => if i = 0 then 1 else 0)

def toyCut : OneFoldCut :=
  OneFoldCut.mk (fun _ => Q.mk 1 2 (by omega))

theorem toy_feasible : Feasible toyInst toySol := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j _; exact Int.le_refl 0
  · intro j _; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  · intro i _; exact ⟨by change (0 : Int) * 1 ≤ 1 * 1; decide, by change (1 : Int) * 1 ≤ 2 * 1; decide⟩
  · intro i _; left; rfl
  · intro i hi
    match i with
    | 0 => unfold Q.le; decide
    | 1 => unfold Q.le; decide
    | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))

theorem toy_sol_right_feasible : Feasible toyInst toySolRight := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j _; exact Int.le_refl 0
  · intro j _; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  · intro i _; exact ⟨by change (0 : Int) * 1 ≤ 0 * 1; decide, by change (0 : Int) * 1 ≤ 2 * 1; decide⟩
  · intro i _
    cases Nat.decEq i 0 with
    | isTrue h0 => subst h0; right; rfl
    | isFalse hne => left; dsimp [toySolRight]; simp [hne]
  · intro i hi
    match i with
    | 0 => unfold Q.le; decide
    | 1 => unfold Q.le; decide
    | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))

theorem toy_cut_valid : ValidOneFold toyInst toyCut := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _; unfold toyCut Q.le Q.zero; simp
  · simp [toyInst, toyCut, sumQ, Q.eqv, Q.add, Q.zero, Q.one]
  · simp [toyInst, toyCut, sumQ, Q.eqv, Q.add, Q.mul, Q.neg, Q.zero, Q.one]

theorem toy_cut_holds : Q.le Q.one (cutLHS toyInst toyCut toySol) :=
  one_fold_cut_sound toyInst toyCut toySol (by unfold toyInst Q.le Q.zero Q.two Q.ofInt; decide) toy_feasible toy_cut_valid

def toyLeafLeft : LeafCert :=
  LeafCert.mk
    (fun i => decide (i = 0))
    (fun _ => false)
    [(Q.two, toyCut)]
    []
    Q.one
    (by decide)

def toyLeafRight : LeafCert :=
  LeafCert.mk
    (fun _ => false)
    (fun i => decide (i = 0))
    [(Q.ofInt 4, toyCut)]
    []
    Q.two
    (by decide)

def toyCertTree : CertTree :=
  CertTree.branch (Disj.var 0) (CertTree.leaf toyLeafLeft) (CertTree.leaf toyLeafRight)

theorem toy_cert_tree_valid : CertTreeValid toyInst [] toyCertTree Q.two := by
  refine ⟨by dsimp [disjInBounds, toyInst]; omega, ?_, ?_⟩
  · refine ⟨?_, by unfold leafBound toyLeafLeft toyInst toyCut Q.le; decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _ h0 z hp
      have hi0 : i = 0 := of_decide_eq_true h0
      subst hi0
      exact hp.1
    · intro _ _ h1; cases h1
    · intro mc hmc
      cases hmc with
      | head => exact ⟨by unfold Q.le Q.zero Q.two; decide, toy_cut_valid⟩
      | tail _ hnil => cases hnil
    · intro mb hmb; cases hmb
    · intro j hj
      match j with
      | 0 => unfold aggCutRs toyLeafLeft toyInst toyCut Q.le; decide
      | 1 => unfold aggCutRs toyLeafLeft toyInst toyCut Q.le; decide
      | k + 2 => exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  · refine ⟨?_, by unfold leafBound toyLeafRight toyInst toyCut Q.le; decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h0; cases h0
    · intro i _ h1 z hp
      have hi0 : i = 0 := of_decide_eq_true h1
      subst hi0
      exact hp.1
    · intro mc hmc
      cases hmc with
      | head => exact ⟨by unfold Q.le Q.zero Q.ofInt; decide, toy_cut_valid⟩
      | tail _ hnil => cases hnil
    · intro mb hmb; cases hmb
    · intro j hj
      match j with
      | 0 => unfold aggCutRs toyLeafRight toyInst toyCut Q.le; decide
      | 1 => unfold aggCutRs toyLeafRight toyInst toyCut Q.le; decide
      | k + 2 => exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left 2 k))

theorem toy_tree_valid : TreeValid toyInst [] (certToProofTree toyInst toyCertTree) Q.two :=
  cert_tree_to_tree_valid toyInst [] toyCertTree Q.two
    (by unfold toyInst Q.le Q.zero Q.ofInt; decide)
    toy_cert_tree_valid

theorem toy_tree_global_bound :
    ∀ sol, Feasible toyInst sol → Q.le Q.two (svmObj toyInst sol) :=
  cert_tree_global_bound toyInst toyCertTree Q.two
    (by unfold toyInst Q.le Q.zero Q.ofInt; decide)
    toy_cert_tree_valid

def junkCut : OneFoldCut :=
  OneFoldCut.mk (fun i => if i = 0 then Q.one else Q.zero)

def junkSol : SVMSolution :=
  SVMSolution.mk
    (fun _ => Q.zero)
    (fun _ => Q.zero)
    Q.one
    (fun i => if i = 0 then Q.zero else Q.two)
    (fun _ => 0)

theorem junk_model_violates_unbalanced_cut :
    Feasible toyInst junkSol ∧ ¬ ValidOneFold toyInst junkCut ∧ ¬ Q.le Q.one (cutLHS toyInst junkCut junkSol) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j _; exact Int.le_refl 0
    · intro j _; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    · intro i hi
      match i with
      | 0 => exact ⟨by unfold Q.le; decide, by unfold Q.le; decide⟩
      | 1 => exact ⟨by unfold Q.le; decide, by unfold Q.le; decide⟩
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · intro i _; left; rfl
    · intro i hi
      match i with
      | 0 => unfold Q.le; decide
      | 1 => unfold Q.le; decide
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  · intro hv
    have hy0 := hv.2.2
    simp [toyInst, junkCut, sumQ, Q.eqv, Q.add, Q.mul, Q.neg, Q.zero, Q.one] at hy0
  · unfold Q.le; decide



/-! ### 6. v2.0.0 Low-Rank Box-Partition, Convex-Envelope, Rank-Residual Absorption, and Exact Closure -/

def Q.lt (a b : Q) : Prop := a.n * b.d < b.n * a.d

def Q.max (a b : Q) : Q :=
  if a.n * b.d ≤ b.n * a.d then b else a

theorem q_le_total (a b : Q) : Q.le a b ∨ Q.le b a :=
  Int.le_total (a.n * b.d) (b.n * a.d)

theorem q_lt_irrefl (a : Q) : ¬ Q.lt a a := by
  unfold Q.lt; omega

theorem q_not_le_of_lt (a b : Q) (h : Q.lt a b) : ¬ Q.le b a := by
  unfold Q.lt Q.le at *; omega

theorem q_le_of_lt (a b : Q) (h : Q.lt a b) : Q.le a b := by
  unfold Q.lt Q.le at *; omega

theorem q_max_ge_left (a b : Q) : Q.le a (Q.max a b) := by
  unfold Q.max
  split
  · assumption
  · exact q_le_refl a

theorem q_max_ge_right (a b : Q) : Q.le b (Q.max a b) := by
  unfold Q.max
  split
  · exact q_le_refl b
  · unfold Q.le; omega

theorem q_le_min_iff (x a b : Q) : Q.le x (Q.min a b) ↔ Q.le x a ∧ Q.le x b := by
  constructor
  · intro h
    exact ⟨q_le_trans x (Q.min a b) a h (q_min_le_left a b),
           q_le_trans x (Q.min a b) b h (q_min_le_right a b)⟩
  · intro ⟨ha, hb⟩
    unfold Q.min
    split
    · exact ha
    · exact hb

theorem q_neg_le_neg (a b : Q) (h : Q.le a b) : Q.le (Q.neg b) (Q.neg a) := by
  simp only [Q.le, Q.neg] at *
  have h1 : -(b.n * a.d) ≤ -(a.n * b.d) := Int.neg_le_neg h
  rw [Int.neg_mul, Int.neg_mul]
  exact h1

theorem q_sub_le_sub (a b c d : Q) (hab : Q.le a b) (hdc : Q.le d c) :
    Q.le (Q.sub a c) (Q.sub b d) :=
  q_add_le_add a b (Q.neg c) (Q.neg d) hab (q_neg_le_neg d c hdc)

theorem q_sub_nonneg_of_le (a b : Q) (h : Q.le a b) : Q.le Q.zero (Q.sub b a) := by
  simp only [Q.le, Q.zero, Q.sub, Q.add, Q.neg] at *
  rw [Int.neg_mul]; omega

theorem q_sub_pos_of_lt (a b : Q) (h : Q.lt a b) : 0 < (Q.sub b a).n := by
  simp only [Q.lt, Q.sub, Q.add, Q.neg] at *
  rw [Int.neg_mul]; omega

theorem q_le_of_mul_le_mul_pos_right (a b c : Q) (hc : 0 < c.n)
    (h : Q.le (Q.mul a c) (Q.mul b c)) : Q.le a b := by
  simp only [Q.le, Q.mul] at *
  have hcd : 0 < c.n * c.d := Int.mul_pos hc c.hd
  have e1 : a.n * c.n * (b.d * c.d) = (a.n * b.d) * (c.n * c.d) := by ac_rfl
  have e2 : b.n * c.n * (a.d * c.d) = (b.n * a.d) * (c.n * c.d) := by ac_rfl
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hcd

theorem q_add_neg_self (a : Q) : Q.eqv (Q.add a (Q.neg a)) Q.zero := by
  simp only [Q.eqv, Q.add, Q.neg, Q.zero]
  rw [Int.neg_mul]; omega

theorem q_sub_self_zero (a : Q) : Q.eqv (Q.sub a a) Q.zero :=
  q_add_neg_self a

theorem q_add_sub_cancel (a b : Q) : Q.eqv (Q.add a (Q.sub b a)) b := by
  unfold Q.sub
  have c1 := q_eqv_add _ _ _ _ (q_eqv_refl a) (q_add_comm b (Q.neg a))
  have c2 := q_eqv_symm _ _ (q_add_assoc a (Q.neg a) b)
  have c3 := q_eqv_add _ _ _ _ (q_add_neg_self a) (q_eqv_refl b)
  exact q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ c2 (q_eqv_trans _ _ _ c3 (q_add_zero_left b)))

theorem q_sub_add_cancel (a b : Q) : Q.eqv (Q.add (Q.sub a b) b) a :=
  q_eqv_trans _ _ _ (q_add_comm (Q.sub a b) b) (q_add_sub_cancel b a)

theorem q_sub_add_sub (a b c : Q) : Q.eqv (Q.add (Q.sub a b) (Q.sub b c)) (Q.sub a c) := by
  unfold Q.sub
  have c1 := q_add_assoc a (Q.neg b) (Q.add b (Q.neg c))
  have c2 := q_eqv_symm _ _ (q_add_assoc (Q.neg b) b (Q.neg c))
  have c3 := q_eqv_add _ _ _ _ (q_eqv_trans _ _ _ (q_add_comm (Q.neg b) b) (q_add_neg_self b)) (q_eqv_refl (Q.neg c))
  have c4 := q_eqv_trans _ _ _ c2 (q_eqv_trans _ _ _ c3 (q_add_zero_left (Q.neg c)))
  exact q_eqv_trans _ _ _ c1 (q_eqv_add _ _ _ _ (q_eqv_refl a) c4)

theorem q_mul_sub_left (c a b : Q) : Q.eqv (Q.mul c (Q.sub a b)) (Q.sub (Q.mul c a) (Q.mul c b)) := by
  have h1 := q_mul_add_left c a (Q.neg b)
  have h2 : Q.eqv (Q.mul c (Q.neg b)) (Q.neg (Q.mul c b)) := by
    simp only [Q.eqv, Q.mul, Q.neg]
    rw [Int.mul_neg, Int.neg_mul]
  exact q_eqv_trans _ _ _ h1 (q_eqv_add _ _ _ _ (q_eqv_refl _) h2)

theorem q_neg_neg (a : Q) : Q.eqv (Q.neg (Q.neg a)) a := by
  simp only [Q.eqv, Q.neg, Int.neg_neg]

theorem q_le_abs_self (a : Q) : Q.le a (Q.abs a) := by
  unfold Q.abs
  split
  · exact q_le_refl a
  · rename_i h
    simp only [Q.le, Q.neg]
    have hneg : a.n < 0 := by omega
    have h1 : a.n * a.d ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hneg) (Int.le_of_lt a.hd)
    have h2 : 0 ≤ -a.n * a.d := Int.mul_nonneg (by omega) (Int.le_of_lt a.hd)
    omega

theorem q_neg_le_abs_self (a : Q) : Q.le (Q.neg a) (Q.abs a) := by
  unfold Q.abs
  split
  · rename_i h
    simp only [Q.le, Q.neg]
    have h1 : -a.n * a.d ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt a.hd)
    have h2 : 0 ≤ a.n * a.d := Int.mul_nonneg h (Int.le_of_lt a.hd)
    omega
  · exact q_le_refl (Q.neg a)

theorem q_abs_le_of_bounds (a b : Q) (h1 : Q.le (Q.neg b) a) (h2 : Q.le a b) : Q.le (Q.abs a) b := by
  unfold Q.abs
  split
  · exact h2
  · exact q_le_trans _ _ _ (q_neg_le_neg (Q.neg b) a h1) (q_eqv_le _ _ (q_neg_neg b))

theorem q_abs_neg_eqv (e : Q) : Q.eqv (Q.abs (Q.neg e)) (Q.abs e) := by
  have h1 : Q.le (Q.abs (Q.neg e)) (Q.abs e) :=
    q_abs_le_of_bounds (Q.neg e) (Q.abs e) (q_neg_le_neg e (Q.abs e) (q_le_abs_self e)) (q_neg_le_abs_self e)
  have h2 : Q.le (Q.abs e) (Q.abs (Q.neg e)) :=
    q_abs_le_of_bounds e (Q.abs (Q.neg e))
      (q_neg_le_neg (Q.neg e) (Q.abs (Q.neg e)) (q_le_abs_self (Q.neg e)) |> fun h => q_le_trans _ _ _ h (q_eqv_le _ _ (q_neg_neg e)))
      (q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_neg_neg e))) (q_neg_le_abs_self (Q.neg e)))
  unfold Q.le Q.eqv at *; omega

theorem q_abs_mul_le (e u eps : Q) (he : Q.le (Q.abs e) eps) :
    Q.le (Q.neg (Q.mul eps (Q.abs u))) (Q.mul e u) ∧ Q.le (Q.mul e u) (Q.mul eps (Q.abs u)) := by
  have hu1 : Q.le (Q.neg (Q.abs u)) u :=
    q_le_trans _ _ _ (q_neg_le_neg (Q.neg u) (Q.abs u) (q_neg_le_abs_self u)) (q_eqv_le _ _ (q_neg_neg u))
  have hu2 : Q.le u (Q.abs u) := q_le_abs_self u
  have habs_e_u : Q.le (Q.mul e u) (Q.mul (Q.abs e) (Q.abs u)) :=
    q_mul_le_abs_mul e u (Q.abs u) hu1 hu2
  have hneg_e_u : Q.le (Q.mul (Q.neg e) u) (Q.mul (Q.abs (Q.neg e)) (Q.abs u)) :=
    q_mul_le_abs_mul (Q.neg e) u (Q.abs u) hu1 hu2
  have hstep : Q.le (Q.mul (Q.abs e) (Q.abs u)) (Q.mul eps (Q.abs u)) := by
    have hc := q_mul_le_mul_left (Q.abs u) (Q.abs e) eps (q_abs_nonneg u) he
    have c1 : Q.eqv (Q.mul (Q.abs e) (Q.abs u)) (Q.mul (Q.abs u) (Q.abs e)) := by simp only [Q.eqv, Q.mul]; ac_rfl
    have c2 : Q.eqv (Q.mul (Q.abs u) eps) (Q.mul eps (Q.abs u)) := by simp only [Q.eqv, Q.mul]; ac_rfl
    exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
  have hup : Q.le (Q.mul e u) (Q.mul eps (Q.abs u)) := q_le_trans _ _ _ habs_e_u hstep
  have hlo : Q.le (Q.neg (Q.mul eps (Q.abs u))) (Q.mul e u) := by
    have h1 : Q.le (Q.mul (Q.neg e) u) (Q.mul eps (Q.abs u)) :=
      q_le_trans _ _ _ hneg_e_u (q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_mul_right _ _ (Q.abs u) (q_abs_neg_eqv e))) hstep)
    have hmul_neg : Q.eqv (Q.neg (Q.mul e u)) (Q.mul (Q.neg e) u) := by
      simp only [Q.eqv, Q.mul, Q.neg]; rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have hneg_le : Q.le (Q.neg (Q.mul e u)) (Q.mul eps (Q.abs u)) :=
      q_le_trans _ _ _ (q_eqv_le _ _ hmul_neg) h1
    exact q_le_trans _ _ _ (q_neg_le_neg _ _ hneg_le) (q_eqv_le _ _ (q_neg_neg _))
  exact ⟨hlo, hup⟩

theorem sumQ_neg (n : Nat) (f : Nat → Q) :
    Q.eqv (sumQ n (fun i => Q.neg (f i))) (Q.neg (sumQ n f)) := by
  induction n with
  | zero => simp only [sumQ, Q.neg, Q.zero, Q.eqv]; decide
  | succ k ih =>
    unfold sumQ
    have h1 : Q.eqv (Q.add (Q.neg (sumQ k f)) (Q.neg (f k))) (Q.neg (Q.add (sumQ k f) (f k))) := by
      simp only [Q.eqv, Q.add, Q.neg]
      rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
    exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ ih (q_eqv_refl _)) h1

theorem sumQ_sub (n : Nat) (f g : Nat → Q) :
    Q.eqv (sumQ n (fun i => Q.sub (f i) (g i))) (Q.sub (sumQ n f) (sumQ n g)) := by
  have h1 := sumQ_add n f (fun i => Q.neg (g i))
  have h2 := q_eqv_add _ _ _ _ (q_eqv_refl (sumQ n f)) (sumQ_neg n g)
  exact q_eqv_trans _ _ _ h1 h2

/-! #### 6.1 Exact Ramp-Loss Decomposition and Zero-Division Convex Envelopes -/

def margin (inst : SVMInstance) (sol : SVMSolution) (i : Nat) : Q :=
  Q.add (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))) (Q.mul (inst.y i) sol.b)

def rowCost (inst : SVMInstance) (sol : SVMSolution) (i : Nat) : Q :=
  Q.add (Q.mul (inst.cx i) (sol.xi i)) (Q.mul (inst.cz i) (Q.ofInt (sol.z i)))

def rampPsi (cx cz m : Q) : Q :=
  Q.min cz (Q.mul cx (Q.max Q.zero (Q.sub Q.one m)))

theorem feasible_z0_hinge (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n) (hz0 : sol.z i = 0) :
    Q.le (Q.sub Q.one (margin inst sol i)) (sol.xi i) := by
  have hrow := hfeas.2.2.2.2 i hi
  have hzm : Q.eqv (Q.mul inst.bigM (Q.ofInt (sol.z i))) Q.zero := by
    rw [hz0]; exact q_mul_zero_right inst.bigM
  have hrhs :
      Q.eqv
        (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                      (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
               (Q.mul (inst.y i) sol.b))
        (Q.add (sol.xi i) (margin inst sol i)) := by
    have h1 := q_eqv_add _ _ _ _ (q_eqv_refl (sol.xi i)) hzm
    have h2 := q_eqv_trans _ _ _ h1 (q_add_zero_right (sol.xi i))
    have h3 := q_eqv_add _ _ _ _ h2 (q_eqv_refl (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
    have h4 := q_eqv_add _ _ _ _ h3 (q_eqv_refl (Q.mul (inst.y i) sol.b))
    exact q_eqv_trans _ _ _ h4 (q_add_assoc _ _ _)
  have h1le : Q.le Q.one (Q.add (sol.xi i) (margin inst sol i)) :=
    q_le_trans _ _ _ hrow (q_eqv_le _ _ hrhs)
  have hsub := q_add_le_add _ _ (Q.neg (margin inst sol i)) (Q.neg (margin inst sol i)) h1le (q_le_refl _)
  have hcancel : Q.eqv (Q.add (Q.add (sol.xi i) (margin inst sol i)) (Q.neg (margin inst sol i))) (sol.xi i) := by
    have c1 := q_add_assoc (sol.xi i) (margin inst sol i) (Q.neg (margin inst sol i))
    exact q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _))
  exact q_le_trans _ _ _ hsub (q_eqv_le _ _ hcancel)

theorem feasible_z1_excess (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n) (hz1 : sol.z i = 1) :
    Q.le (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i)) (sol.xi i) := by
  have hrow := hfeas.2.2.2.2 i hi
  have hzm : Q.eqv (Q.mul inst.bigM (Q.ofInt (sol.z i))) inst.bigM := by
    rw [hz1]; exact q_mul_one_right inst.bigM
  have hrhs :
      Q.eqv
        (Q.add (Q.add (Q.add (sol.xi i) (Q.mul inst.bigM (Q.ofInt (sol.z i))))
                      (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
               (Q.mul (inst.y i) sol.b))
        (Q.add (Q.add (sol.xi i) inst.bigM) (margin inst sol i)) := by
    have h1 := q_eqv_add _ _ _ _ (q_eqv_refl (sol.xi i)) hzm
    have h2 := q_eqv_add _ _ _ _ h1 (q_eqv_refl (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
    have h3 := q_eqv_add _ _ _ _ h2 (q_eqv_refl (Q.mul (inst.y i) sol.b))
    exact q_eqv_trans _ _ _ h3 (q_add_assoc _ _ _)
  have h1le : Q.le Q.one (Q.add (Q.add (sol.xi i) inst.bigM) (margin inst sol i)) :=
    q_le_trans _ _ _ hrow (q_eqv_le _ _ hrhs)
  have hstep1 := q_add_le_add _ _ (Q.neg (margin inst sol i)) (Q.neg (margin inst sol i)) h1le (q_le_refl _)
  have hstep2 := q_add_le_add _ _ (Q.neg inst.bigM) (Q.neg inst.bigM) hstep1 (q_le_refl _)
  have hleft : Q.eqv (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))
                     (Q.add (Q.add Q.one (Q.neg (margin inst sol i))) (Q.neg inst.bigM)) := by
    unfold Q.sub
    have c1 := q_add_assoc Q.one (Q.neg inst.bigM) (Q.neg (margin inst sol i))
    have c2 := q_eqv_add _ _ _ _ (q_eqv_refl Q.one) (q_add_comm (Q.neg inst.bigM) (Q.neg (margin inst sol i)))
    have c3 := q_eqv_symm _ _ (q_add_assoc Q.one (Q.neg (margin inst sol i)) (Q.neg inst.bigM))
    exact q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ c2 c3)
  have hright :
      Q.eqv (Q.add (Q.add (Q.add (Q.add (sol.xi i) inst.bigM) (margin inst sol i)) (Q.neg (margin inst sol i))) (Q.neg inst.bigM))
            (sol.xi i) := by
    have c1 : Q.eqv (Q.add (Q.add (Q.add (sol.xi i) inst.bigM) (margin inst sol i)) (Q.neg (margin inst sol i)))
                    (Q.add (sol.xi i) inst.bigM) := by
      have a1 := q_add_assoc (Q.add (sol.xi i) inst.bigM) (margin inst sol i) (Q.neg (margin inst sol i))
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _))
    have c2 := q_eqv_add _ _ _ _ c1 (q_eqv_refl (Q.neg inst.bigM))
    have c3 := q_add_assoc (sol.xi i) inst.bigM (Q.neg inst.bigM)
    exact q_eqv_trans _ _ _ c2 (q_eqv_trans _ _ _ c3 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _)))
  exact q_le_trans _ _ _ (q_eqv_le _ _ hleft) (q_le_trans _ _ _ hstep2 (q_eqv_le _ _ hright))

theorem feasible_z0_margin_ge_m1 (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n) (hz0 : sol.z i = 0) :
    Q.le (Q.ofInt (-1)) (margin inst sol i) := by
  have h1 := feasible_z0_hinge inst sol i hfeas hi hz0
  have h3 : Q.le (Q.sub Q.one (margin inst sol i)) Q.two := q_le_trans _ _ _ h1 (hfeas.2.2.1 i hi).2
  have h4 := q_add_le_add _ _ (margin inst sol i) (margin inst sol i) h3 (q_le_refl _)
  have h5 := q_add_le_add _ _ (Q.neg Q.two) (Q.neg Q.two) h4 (q_le_refl _)
  have hL : Q.eqv (Q.ofInt (-1)) (Q.add (Q.add (Q.sub Q.one (margin inst sol i)) (margin inst sol i)) (Q.neg Q.two)) := by
    have c2 := q_eqv_add _ _ _ _ (q_sub_add_cancel Q.one (margin inst sol i)) (q_eqv_refl (Q.neg Q.two))
    have c3 : Q.eqv (Q.ofInt (-1)) (Q.add Q.one (Q.neg Q.two)) := by simp only [Q.eqv, Q.ofInt, Q.one, Q.two, Q.add, Q.neg]; decide
    exact q_eqv_trans _ _ _ c3 (q_eqv_symm _ _ c2)
  have hR : Q.eqv (Q.add (Q.add Q.two (margin inst sol i)) (Q.neg Q.two)) (margin inst sol i) := by
    have a1 := q_eqv_add _ _ _ _ (q_add_comm Q.two (margin inst sol i)) (q_eqv_refl (Q.neg Q.two))
    have a2 := q_add_assoc (margin inst sol i) Q.two (Q.neg Q.two)
    exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _)))
  exact q_le_trans _ _ _ (q_eqv_le _ _ hL) (q_le_trans _ _ _ h5 (q_eqv_le _ _ hR))

theorem feasible_forced_z1 (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n)
    (hlt : Q.lt (margin inst sol i) (Q.ofInt (-1))) :
    sol.z i = 1 := by
  cases hfeas.2.2.2.1 i hi with
  | inl hz0 => exact absurd (feasible_z0_margin_ge_m1 inst sol i hfeas hi hz0) (q_not_le_of_lt _ _ hlt)
  | inr hz1 => exact hz1

theorem feasible_margin_ge_domain (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n) (hM : Q.le Q.zero inst.bigM) :
    Q.le (Q.sub (Q.ofInt (-1)) inst.bigM) (margin inst sol i) := by
  cases hfeas.2.2.2.1 i hi with
  | inl hz0 =>
    have hm1 := feasible_z0_margin_ge_m1 inst sol i hfeas hi hz0
    have hdom : Q.le (Q.sub (Q.ofInt (-1)) inst.bigM) (Q.ofInt (-1)) := by
      have h1 := q_add_le_add (Q.ofInt (-1)) (Q.ofInt (-1)) (Q.neg inst.bigM) (Q.neg Q.zero) (q_le_refl _) (q_neg_le_neg Q.zero inst.bigM hM)
      have h2 : Q.eqv (Q.add (Q.ofInt (-1)) (Q.neg Q.zero)) (Q.ofInt (-1)) := by simp only [Q.eqv, Q.add, Q.neg, Q.zero, Q.ofInt]; decide
      exact q_le_trans _ _ _ h1 (q_eqv_le _ _ h2)
    exact q_le_trans _ _ _ hdom hm1
  | inr hz1 =>
    have hex := feasible_z1_excess inst sol i hfeas hi hz1
    have h3 : Q.le (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i)) Q.two := q_le_trans _ _ _ hex (hfeas.2.2.1 i hi).2
    have h4 := q_add_le_add _ _ (margin inst sol i) (margin inst sol i) h3 (q_le_refl _)
    have h5 := q_add_le_add _ _ (Q.neg Q.two) (Q.neg Q.two) h4 (q_le_refl _)
    have hL : Q.eqv (Q.sub (Q.ofInt (-1)) inst.bigM)
                    (Q.add (Q.add (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i)) (margin inst sol i)) (Q.neg Q.two)) := by
      have c2 := q_eqv_add _ _ _ _ (q_sub_add_cancel (Q.sub Q.one inst.bigM) (margin inst sol i)) (q_eqv_refl (Q.neg Q.two))
      have c3 : Q.eqv (Q.sub (Q.ofInt (-1)) inst.bigM) (Q.add (Q.sub Q.one inst.bigM) (Q.neg Q.two)) := by
        have h1m2 : Q.eqv (Q.ofInt (-1)) (Q.add Q.one (Q.neg Q.two)) := by
          simp only [Q.eqv, Q.ofInt, Q.one, Q.two, Q.add, Q.neg]; decide
        have a1 := q_eqv_add _ _ _ _ h1m2 (q_eqv_refl (Q.neg inst.bigM))
        have a2 := q_add_assoc Q.one (Q.neg Q.two) (Q.neg inst.bigM)
        have a3 := q_eqv_add _ _ _ _ (q_eqv_refl Q.one) (q_add_comm (Q.neg Q.two) (Q.neg inst.bigM))
        have a4 := q_eqv_symm _ _ (q_add_assoc Q.one (Q.neg inst.bigM) (Q.neg Q.two))
        exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 (q_eqv_trans _ _ _ a3 a4))
      exact q_eqv_trans _ _ _ c3 (q_eqv_symm _ _ c2)
    have hR : Q.eqv (Q.add (Q.add Q.two (margin inst sol i)) (Q.neg Q.two)) (margin inst sol i) := by
      have a1 := q_eqv_add _ _ _ _ (q_add_comm Q.two (margin inst sol i)) (q_eqv_refl (Q.neg Q.two))
      have a2 := q_add_assoc (margin inst sol i) Q.two (Q.neg Q.two)
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _)))
    exact q_le_trans _ _ _ (q_eqv_le _ _ hL) (q_le_trans _ _ _ h5 (q_eqv_le _ _ hR))

theorem ramp_loss_decomp (inst : SVMInstance) (sol : SVMSolution) (i : Nat)
    (hfeas : Feasible inst sol) (hi : i < inst.n)
    (hcx : Q.le Q.zero (inst.cx i))
    (hM : Q.le Q.two inst.bigM) :
    Q.le (Q.add (rampPsi (inst.cx i) (inst.cz i) (margin inst sol i))
                (Q.mul (inst.cx i) (Q.max Q.zero (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i)))))
         (rowCost inst sol i) := by
  have hxi_nn := (hfeas.2.2.1 i hi).1
  cases hfeas.2.2.2.1 i hi with
  | inl hz0 =>
    have hhinge := feasible_z0_hinge inst sol i hfeas hi hz0
    have hm1 := feasible_z0_margin_ge_m1 inst sol i hfeas hi hz0
    have hex_le0 : Q.le (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i)) Q.zero := by
      have h1 : Q.le (Q.sub Q.one inst.bigM) (Q.ofInt (-1)) := by
        simp only [Q.le, Q.sub, Q.add, Q.neg, Q.one, Q.two, Q.ofInt] at *
        omega
      have h2 : Q.le (Q.sub Q.one inst.bigM) (margin inst sol i) := q_le_trans _ _ _ h1 hm1
      have h3 := q_sub_le_sub _ _ _ _ h2 (q_le_refl (margin inst sol i))
      exact q_le_trans _ _ _ h3 (q_eqv_le _ _ (q_sub_self_zero _))
    have hmax_ex : Q.le (Q.max Q.zero (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))) Q.zero := by
      unfold Q.max
      split
      · exact hex_le0
      · exact q_le_refl Q.zero
    have hmax_h : Q.le (Q.max Q.zero (Q.sub Q.one (margin inst sol i))) (sol.xi i) := by
      unfold Q.max
      split
      · exact hhinge
      · exact hxi_nn
    have hpsi : Q.le (rampPsi (inst.cx i) (inst.cz i) (margin inst sol i)) (Q.mul (inst.cx i) (sol.xi i)) :=
      q_le_trans _ _ _ (q_min_le_right _ _) (q_mul_le_mul_left _ _ _ hcx hmax_h)
    have hex_term : Q.le (Q.mul (inst.cx i) (Q.max Q.zero (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))))
                         (Q.mul (inst.cz i) (Q.ofInt (sol.z i))) := by
      have h1 := q_mul_le_mul_left (inst.cx i) _ Q.zero hcx hmax_ex
      have h2 := q_eqv_le _ _ (q_mul_zero_right (inst.cx i))
      have h3 : Q.eqv Q.zero (Q.mul (inst.cz i) (Q.ofInt (sol.z i))) := by
        rw [hz0]; exact q_eqv_symm _ _ (q_mul_zero_right (inst.cz i))
      exact q_le_trans _ _ _ h1 (q_le_trans _ _ _ h2 (q_eqv_le _ _ h3))
    exact q_add_le_add _ _ _ _ hpsi hex_term
  | inr hz1 =>
    have hex := feasible_z1_excess inst sol i hfeas hi hz1
    have hmax_ex : Q.le (Q.max Q.zero (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))) (sol.xi i) := by
      unfold Q.max
      split
      · exact hex
      · exact hxi_nn
    have hpsi : Q.le (rampPsi (inst.cx i) (inst.cz i) (margin inst sol i)) (Q.mul (inst.cz i) (Q.ofInt (sol.z i))) := by
      have h1 := q_min_le_left (inst.cz i) (Q.mul (inst.cx i) (Q.max Q.zero (Q.sub Q.one (margin inst sol i))))
      have h2 : Q.eqv (inst.cz i) (Q.mul (inst.cz i) (Q.ofInt (sol.z i))) := by
        rw [hz1]; exact q_eqv_symm _ _ (q_mul_one_right (inst.cz i))
      exact q_le_trans _ _ _ h1 (q_eqv_le _ _ h2)
    have hsum := q_add_le_add _ _ _ _ hpsi (q_mul_le_mul_left _ _ _ hcx hmax_ex)
    exact q_le_trans _ _ _ hsum (q_eqv_le _ _ (q_add_comm _ _))

theorem env_full_sound (cx cz U m : Q)
    (hcx : Q.le Q.zero cx)
    (hU : Q.le cz (Q.mul cx (Q.sub Q.one U)))
    (hm : Q.le m U) :
    Q.le cz (rampPsi cx cz m) := by
  unfold rampPsi
  apply (q_le_min_iff cz cz _).mpr
  refine ⟨q_le_refl cz, ?_⟩
  have h1 : Q.le (Q.sub Q.one U) (Q.sub Q.one m) := q_sub_le_sub Q.one Q.one U m (q_le_refl Q.one) hm
  have h2 : Q.le (Q.sub Q.one m) (Q.max Q.zero (Q.sub Q.one m)) := q_max_ge_right _ _
  exact q_le_trans _ _ _ hU (q_mul_le_mul_left cx _ _ hcx (q_le_trans _ _ _ h1 h2))

theorem env_hinge_sound (cx cz L m lam : Q)
    (hcx : Q.le Q.zero cx) (hcz : Q.le Q.zero cz)
    (hlam_nn : Q.le Q.zero lam) (hlam_cap : Q.le lam cx)
    (hL : Q.le (Q.mul cx (Q.sub Q.one L)) cz) (hm : Q.le L m) :
    Q.le (Q.mul lam (Q.sub Q.one m)) (rampPsi cx cz m) := by
  unfold rampPsi
  apply (q_le_min_iff _ _ _).mpr
  have h1 : Q.le (Q.sub Q.one m) (Q.sub Q.one L) := q_sub_le_sub Q.one Q.one m L (q_le_refl Q.one) hm
  constructor
  · have h2 : Q.le (Q.mul lam (Q.sub Q.one m)) (Q.mul lam (Q.sub Q.one L)) :=
      q_mul_le_mul_left lam _ _ hlam_nn h1
    cases q_le_total Q.zero (Q.sub Q.one L) with
    | inl hpos =>
      have h3 : Q.le (Q.mul lam (Q.sub Q.one L)) (Q.mul cx (Q.sub Q.one L)) := by
        have hc := q_mul_le_mul_left (Q.sub Q.one L) lam cx hpos hlam_cap
        have c1 : Q.eqv (Q.mul lam (Q.sub Q.one L)) (Q.mul (Q.sub Q.one L) lam) := by simp only [Q.eqv, Q.mul]; ac_rfl
        have c2 : Q.eqv (Q.mul (Q.sub Q.one L) cx) (Q.mul cx (Q.sub Q.one L)) := by simp only [Q.eqv, Q.mul]; ac_rfl
        exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
      exact q_le_trans _ _ _ h2 (q_le_trans _ _ _ h3 hL)
    | inr hneg =>
      have h3 : Q.le (Q.mul lam (Q.sub Q.one L)) Q.zero :=
        q_le_trans _ _ _ (q_mul_le_mul_left lam _ Q.zero hlam_nn hneg) (q_eqv_le _ _ (q_mul_zero_right lam))
      exact q_le_trans _ _ _ h2 (q_le_trans _ _ _ h3 hcz)
  · cases q_le_total Q.zero (Q.sub Q.one m) with
    | inl hpos =>
      have hc := q_mul_le_mul_left (Q.sub Q.one m) lam cx hpos hlam_cap
      have c1 : Q.eqv (Q.mul lam (Q.sub Q.one m)) (Q.mul (Q.sub Q.one m) lam) := by simp only [Q.eqv, Q.mul]; ac_rfl
      have c2 : Q.eqv (Q.mul (Q.sub Q.one m) cx) (Q.mul cx (Q.sub Q.one m)) := by simp only [Q.eqv, Q.mul]; ac_rfl
      have h2 := q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
      exact q_le_trans _ _ _ h2 (q_mul_le_mul_left cx _ _ hcx (q_max_ge_right _ _))
    | inr hneg =>
      have h2 := q_le_trans _ _ _ (q_mul_le_mul_left lam _ Q.zero hlam_nn hneg) (q_eqv_le _ _ (q_mul_zero_right lam))
      have h3 := q_mul_le_mul_left cx Q.zero (Q.max Q.zero (Q.sub Q.one m)) hcx (q_max_ge_left _ _)
      exact q_le_trans _ _ _ h2 (q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_zero_right cx))) h3)

theorem env_chord1_sound (cx cz L m lam : Q)
    (hcx : Q.le Q.zero cx)
    (hlam_nn : Q.le Q.zero lam) (hL_lt1 : Q.lt L Q.one)
    (hL_tau : Q.le cz (Q.mul cx (Q.sub Q.one L)))
    (hcap : Q.le (Q.mul lam (Q.sub Q.one L)) cz)
    (hm : Q.le L m) :
    Q.le (Q.mul lam (Q.sub Q.one m)) (rampPsi cx cz m) := by
  have h1mL_pos : 0 < (Q.sub Q.one L).n := q_sub_pos_of_lt L Q.one hL_lt1
  have hlam_le_cx : Q.le lam cx :=
    q_le_of_mul_le_mul_pos_right lam cx (Q.sub Q.one L) h1mL_pos (q_le_trans _ _ _ hcap hL_tau)
  unfold rampPsi
  apply (q_le_min_iff _ _ _).mpr
  constructor
  · have h1 : Q.le (Q.sub Q.one m) (Q.sub Q.one L) := q_sub_le_sub Q.one Q.one m L (q_le_refl Q.one) hm
    exact q_le_trans _ _ _ (q_mul_le_mul_left lam _ _ hlam_nn h1) hcap
  · cases q_le_total Q.zero (Q.sub Q.one m) with
    | inl hpos =>
      have hc := q_mul_le_mul_left (Q.sub Q.one m) lam cx hpos hlam_le_cx
      have c1 : Q.eqv (Q.mul lam (Q.sub Q.one m)) (Q.mul (Q.sub Q.one m) lam) := by simp only [Q.eqv, Q.mul]; ac_rfl
      have c2 : Q.eqv (Q.mul (Q.sub Q.one m) cx) (Q.mul cx (Q.sub Q.one m)) := by simp only [Q.eqv, Q.mul]; ac_rfl
      have h2 := q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
      exact q_le_trans _ _ _ h2 (q_mul_le_mul_left cx _ _ hcx (q_max_ge_right _ _))
    | inr hneg =>
      have h2 := q_le_trans _ _ _ (q_mul_le_mul_left lam _ Q.zero hlam_nn hneg) (q_eqv_le _ _ (q_mul_zero_right lam))
      have h3 := q_mul_le_mul_left cx Q.zero (Q.max Q.zero (Q.sub Q.one m)) hcx (q_max_ge_left _ _)
      exact q_le_trans _ _ _ h2 (q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_zero_right cx))) h3)

theorem q_neg_sub_flip (a b : Q) : Q.eqv (Q.neg (Q.sub a b)) (Q.sub b a) := by
  simp only [Q.eqv, Q.sub, Q.add, Q.neg]
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul, Int.neg_neg, Int.add_comm]
  have hd : b.d * a.d = a.d * b.d := Int.mul_comm b.d a.d
  rw [hd]

theorem q_sub_one_diff (L U : Q) : Q.eqv (Q.sub (Q.sub Q.one L) (Q.sub Q.one U)) (Q.sub U L) := by
  have h1 := q_neg_sub_flip Q.one U
  have h2 := q_eqv_add _ _ _ _ (q_eqv_refl (Q.sub Q.one L)) h1
  have h3 := q_add_comm (Q.sub Q.one L) (Q.sub U Q.one)
  have h4 := q_sub_add_sub U Q.one L
  exact q_eqv_trans _ _ _ h2 (q_eqv_trans _ _ _ h3 h4)

theorem env_chord2_sound (cx cz L U m lam : Q)
    (hcx : Q.le Q.zero cx) (hlam_nn : Q.le Q.zero lam)
    (hLU : Q.lt L U)
    (hL_tau : Q.le cz (Q.mul cx (Q.sub Q.one L)))
    (hcap : Q.le (Q.mul lam (Q.sub U L)) (Q.sub cz (Q.mul cx (Q.sub Q.one U))))
    (hmL : Q.le L m) (hmU : Q.le m U) :
    Q.le (Q.add (Q.mul cx (Q.sub Q.one U)) (Q.mul lam (Q.sub U m))) (rampPsi cx cz m) := by
  have hUL_pos : 0 < (Q.sub U L).n := q_sub_pos_of_lt L U hLU
  have hsub_eq : Q.eqv (Q.sub (Q.mul cx (Q.sub Q.one L)) (Q.mul cx (Q.sub Q.one U)))
                       (Q.mul cx (Q.sub U L)) := by
    have h1 := q_eqv_symm _ _ (q_mul_sub_left cx (Q.sub Q.one L) (Q.sub Q.one U))
    have h2 := q_sub_one_diff L U
    have c1 : Q.eqv (Q.mul cx (Q.sub (Q.sub Q.one L) (Q.sub Q.one U))) (Q.mul (Q.sub (Q.sub Q.one L) (Q.sub Q.one U)) cx) := by
      simp only [Q.eqv, Q.mul]; ac_rfl
    have c2 := q_eqv_mul_right _ _ cx h2
    have c3 : Q.eqv (Q.mul (Q.sub U L) cx) (Q.mul cx (Q.sub U L)) := by simp only [Q.eqv, Q.mul]; ac_rfl
    exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ c2 c3))
  have hlam_cx_mul : Q.le (Q.mul lam (Q.sub U L)) (Q.mul cx (Q.sub U L)) := by
    have h1 := q_sub_le_sub _ _ _ _ hL_tau (q_le_refl (Q.mul cx (Q.sub Q.one U)))
    exact q_le_trans _ _ _ hcap (q_le_trans _ _ _ h1 (q_eqv_le _ _ hsub_eq))
  have hlam_le_cx : Q.le lam cx :=
    q_le_of_mul_le_mul_pos_right lam cx (Q.sub U L) hUL_pos hlam_cx_mul
  unfold rampPsi
  apply (q_le_min_iff _ _ _).mpr
  constructor
  · have hUm_le_UL : Q.le (Q.sub U m) (Q.sub U L) := q_sub_le_sub U U m L (q_le_refl U) hmL
    have h1 := q_le_trans _ _ _ (q_mul_le_mul_left lam _ _ hlam_nn hUm_le_UL) hcap
    have h2 := q_add_le_add _ _ _ _ (q_le_refl (Q.mul cx (Q.sub Q.one U))) h1
    exact q_le_trans _ _ _ h2 (q_eqv_le _ _ (q_add_sub_cancel _ _))
  · have hUm_nn : Q.le Q.zero (Q.sub U m) := q_sub_nonneg_of_le m U hmU
    have hc := q_mul_le_mul_left (Q.sub U m) lam cx hUm_nn hlam_le_cx
    have c1 : Q.eqv (Q.mul lam (Q.sub U m)) (Q.mul (Q.sub U m) lam) := by simp only [Q.eqv, Q.mul]; ac_rfl
    have c2 : Q.eqv (Q.mul (Q.sub U m) cx) (Q.mul cx (Q.sub U m)) := by simp only [Q.eqv, Q.mul]; ac_rfl
    have h1 := q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
    have h2 := q_add_le_add _ _ _ _ (q_le_refl (Q.mul cx (Q.sub Q.one U))) h1
    have h3 : Q.eqv (Q.add (Q.mul cx (Q.sub Q.one U)) (Q.mul cx (Q.sub U m)))
                    (Q.mul cx (Q.sub Q.one m)) := by
      have a1 := q_eqv_symm _ _ (q_mul_add_left cx (Q.sub Q.one U) (Q.sub U m))
      have a2 := q_sub_add_sub Q.one U m
      have c3 : Q.eqv (Q.mul cx (Q.add (Q.sub Q.one U) (Q.sub U m))) (Q.mul (Q.add (Q.sub Q.one U) (Q.sub U m)) cx) := by
        simp only [Q.eqv, Q.mul]; ac_rfl
      have c4 := q_eqv_mul_right _ _ cx a2
      have c5 : Q.eqv (Q.mul (Q.sub Q.one m) cx) (Q.mul cx (Q.sub Q.one m)) := by simp only [Q.eqv, Q.mul]; ac_rfl
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ c3 (q_eqv_trans _ _ _ c4 c5))
    have h4 := q_le_trans _ _ _ h2 (q_eqv_le _ _ h3)
    exact q_le_trans _ _ _ h4 (q_mul_le_mul_left cx _ _ hcx (q_max_ge_right _ _))

theorem excess_hinge_sound (cx a m eta : Q)
    (hcx : Q.le Q.zero cx) (heta_nn : Q.le Q.zero eta) (heta_cap : Q.le eta cx) :
    Q.le (Q.mul eta (Q.sub a m)) (Q.mul cx (Q.max Q.zero (Q.sub a m))) := by
  cases q_le_total Q.zero (Q.sub a m) with
  | inl hpos =>
    have hc := q_mul_le_mul_left (Q.sub a m) eta cx hpos heta_cap
    have c1 : Q.eqv (Q.mul eta (Q.sub a m)) (Q.mul (Q.sub a m) eta) := by simp only [Q.eqv, Q.mul]; ac_rfl
    have c2 : Q.eqv (Q.mul (Q.sub a m) cx) (Q.mul cx (Q.sub a m)) := by simp only [Q.eqv, Q.mul]; ac_rfl
    have h1 := q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
    exact q_le_trans _ _ _ h1 (q_mul_le_mul_left cx _ _ hcx (q_max_ge_right _ _))
  | inr hneg =>
    have h1 := q_le_trans _ _ _ (q_mul_le_mul_left eta _ Q.zero heta_nn hneg) (q_eqv_le _ _ (q_mul_zero_right eta))
    have h2 := q_mul_le_mul_left cx Q.zero (Q.max Q.zero (Q.sub a m)) hcx (q_max_ge_left _ _)
    exact q_le_trans _ _ _ h1 (q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_mul_zero_right cx))) h2)

theorem domain_bound_sound (dom m mu : Q) (hmu : Q.le Q.zero mu) (hdom : Q.le dom m) :
    Q.le (Q.mul mu (Q.sub dom m)) Q.zero := by
  have h1 : Q.le (Q.sub dom m) Q.zero :=
    q_le_trans _ _ _ (q_sub_le_sub dom m m m hdom (q_le_refl m)) (q_eqv_le _ _ (q_sub_self_zero m))
  exact q_le_trans _ _ _ (q_mul_le_mul_left mu _ Q.zero hmu h1) (q_eqv_le _ _ (q_mul_zero_right mu))

/-! #### 6.2 Exact l1-Norm-Bounded Rank-Residual Absorption, Root-Box Duals, and Gauge Bound -/

theorem obj_ge_l1_norm (inst : SVMInstance) (sol : SVMSolution)
    (hfeas : Feasible inst sol)
    (hcs : ∀ j, j < inst.n → Q.le Q.one (inst.cs j))
    (hcx : ∀ i, i < inst.n → Q.le Q.zero (inst.cx i))
    (hcz : ∀ i, i < inst.n → Q.le Q.zero (inst.cz i)) :
    Q.le (sumQ inst.n (fun j => Q.abs (sol.u j))) (svmObj inst sol) := by
  have hs_ge : Q.le (sumQ inst.n (fun j => Q.abs (sol.u j)))
                    (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
    apply sumQ_le
    intro j hj
    have hu := q_abs_le_of_bounds (sol.u j) (sol.s j) (hfeas.2.1 j hj).1 (hfeas.2.1 j hj).2
    have hs := hfeas.1 j hj
    have h1 : Q.le (sol.s j) (Q.mul (inst.cs j) (sol.s j)) := by
      have hc := q_mul_le_mul_left (sol.s j) Q.one (inst.cs j) hs (hcs j hj)
      have c1 : Q.eqv (sol.s j) (Q.mul (sol.s j) Q.one) := q_eqv_symm _ _ (q_mul_one_right (sol.s j))
      have c2 : Q.eqv (Q.mul (sol.s j) (inst.cs j)) (Q.mul (inst.cs j) (sol.s j)) := by simp only [Q.eqv, Q.mul]; ac_rfl
      exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
    exact q_le_trans _ _ _ hu h1
  have hxi_nn : Q.le Q.zero (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i))) := by
    apply sumQ_nonneg; intro i hi
    exact q_mul_nonneg _ _ (hcx i hi) (hfeas.2.2.1 i hi).1
  have hz_nn : Q.le Q.zero (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i)))) := by
    apply sumQ_nonneg; intro i hi
    have hz0 : Q.le Q.zero (Q.ofInt (sol.z i)) := by
      cases hfeas.2.2.2.1 i hi with
      | inl h0 => rw [h0]; simp only [Q.le, Q.zero, Q.ofInt]; decide
      | inr h1 => rw [h1]; simp only [Q.le, Q.zero, Q.ofInt]; decide
    exact q_mul_nonneg _ _ (hcz i hi) hz0
  unfold svmObj
  have h1 := q_add_le_add _ _ Q.zero _ hs_ge hxi_nn
  have h2 := q_add_le_add _ _ Q.zero _ h1 hz_nn
  have h0 : Q.eqv (sumQ inst.n (fun j => Q.abs (sol.u j)))
                  (Q.add (Q.add (sumQ inst.n (fun j => Q.abs (sol.u j))) Q.zero) Q.zero) :=
    q_eqv_symm _ _ (q_eqv_trans _ _ _ (q_add_zero_right _) (q_add_zero_right _))
  exact q_le_trans _ _ _ (q_eqv_le _ _ h0) h2

def projW (n : Nat) (Qmat : Nat → Nat → Q) (u : Nat → Q) (k : Nat) : Q :=
  sumQ n (fun j => Q.mul (Qmat k j) (u j))

def projMargin (inst : SVMInstance) (r : Nat) (P : Nat → Nat → Q) (Qmat : Nat → Nat → Q)
    (sol : SVMSolution) (i : Nat) : Q :=
  Q.add (sumQ r (fun k => Q.mul (P i k) (projW inst.n Qmat sol.u k))) (Q.mul (inst.y i) sol.b)

theorem q_sub_add_right_cancel (a b c : Q) : Q.eqv (Q.sub (Q.add a c) (Q.add b c)) (Q.sub a b) := by
  have hneg : Q.eqv (Q.neg (Q.add b c)) (Q.add (Q.neg b) (Q.neg c)) := by
    simp only [Q.eqv, Q.add, Q.neg]
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
  have h1 := q_eqv_add _ _ _ _ (q_eqv_refl (Q.add a c)) hneg
  have h2 := q_add_assoc a c (Q.add (Q.neg b) (Q.neg c))
  have h3 := q_eqv_add _ _ _ _ (q_eqv_refl c) (q_add_comm (Q.neg b) (Q.neg c))
  have h4 := q_eqv_symm _ _ (q_add_assoc c (Q.neg c) (Q.neg b))
  have h5 := q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_add_neg_self c) (q_eqv_refl (Q.neg b))) (q_add_zero_left (Q.neg b))
  have h6 := q_eqv_trans _ _ _ h3 (q_eqv_trans _ _ _ h4 h5)
  exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 (q_eqv_add _ _ _ _ (q_eqv_refl a) h6))

theorem rank_residual_absorption (inst : SVMInstance) (sol : SVMSolution)
    (r : Nat) (P Qmat : Nat → Nat → Q) (eps delta T : Q) (i : Nat)
    (hfeas : Feasible inst sol)
    (hcs : ∀ j, j < inst.n → Q.le Q.one (inst.cs j))
    (hcx : ∀ k, k < inst.n → Q.le Q.zero (inst.cx k))
    (hcz : ∀ k, k < inst.n → Q.le Q.zero (inst.cz k))
    (heps_nn : Q.le Q.zero eps)
    (hres : ∀ j, j < inst.n →
      Q.le (Q.abs (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j))))) eps)
    (hdelta : Q.le (Q.mul eps T) delta)
    (hobj : Q.le (svmObj inst sol) T) :
    Q.le (Q.sub (projMargin inst r P Qmat sol i) delta) (margin inst sol i) ∧
    Q.le (margin inst sol i) (Q.add (projMargin inst r P Qmat sol i) delta) := by
  have hl1 : Q.le (sumQ inst.n (fun j => Q.abs (sol.u j))) T :=
    q_le_trans _ _ _ (obj_ge_l1_norm inst sol hfeas hcs hcx hcz) hobj
  have hsum_eps : Q.le (sumQ inst.n (fun j => Q.mul eps (Q.abs (sol.u j)))) delta := by
    have h1 := sumQ_mul_left inst.n eps (fun j => Q.abs (sol.u j))
    have h2 := q_mul_le_mul_left eps _ T heps_nn hl1
    exact q_le_trans _ _ _ (q_eqv_le _ _ h1) (q_le_trans _ _ _ h2 hdelta)
  have hPQ_swap :
      Q.eqv (sumQ r (fun k => Q.mul (P i k) (projW inst.n Qmat sol.u k)))
            (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j))) := by
    have h1 : Q.eqv (sumQ r (fun k => Q.mul (P i k) (sumQ inst.n (fun j => Q.mul (Qmat k j) (sol.u j)))))
                    (sumQ r (fun k => sumQ inst.n (fun j => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j)))) := by
      suffices ∀ m, Q.eqv (sumQ m (fun k => Q.mul (P i k) (sumQ inst.n (fun j => Q.mul (Qmat k j) (sol.u j)))))
                          (sumQ m (fun k => sumQ inst.n (fun j => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j)))) from this r
      intro m; induction m with
      | zero => exact q_eqv_refl Q.zero
      | succ k ih =>
        unfold sumQ
        have hk1 := q_eqv_symm _ _ (sumQ_mul_left inst.n (P i k) (fun j => Q.mul (Qmat k j) (sol.u j)))
        have hk2 : Q.eqv (sumQ inst.n (fun j => Q.mul (P i k) (Q.mul (Qmat k j) (sol.u j))))
                         (sumQ inst.n (fun j => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j))) := by
          suffices ∀ t, Q.eqv (sumQ t (fun j => Q.mul (P i k) (Q.mul (Qmat k j) (sol.u j))))
                              (sumQ t (fun j => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j))) from this inst.n
          intro t; induction t with
          | zero => exact q_eqv_refl Q.zero
          | succ j ihj =>
            unfold sumQ
            exact q_eqv_add _ _ _ _ ihj (q_eqv_symm _ _ (q_mul_assoc (P i k) (Qmat k j) (sol.u j)))
        exact q_eqv_add _ _ _ _ ih (q_eqv_trans _ _ _ hk1 hk2)
    have h2 := sumQ_swap r inst.n (fun k j => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j))
    have h3 : Q.eqv (sumQ inst.n (fun j => sumQ r (fun k => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j))))
                    (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j))) := by
      suffices ∀ t, Q.eqv (sumQ t (fun j => sumQ r (fun k => Q.mul (Q.mul (P i k) (Qmat k j)) (sol.u j))))
                          (sumQ t (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j))) from this inst.n
      intro t; induction t with
      | zero => exact q_eqv_refl Q.zero
      | succ j ihj =>
        unfold sumQ
        exact q_eqv_add _ _ _ _ ihj (sumQ_mul_right r (fun k => Q.mul (P i k) (Qmat k j)) (sol.u j))
    exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)
  have hdiff_eq :
      Q.eqv (Q.sub (margin inst sol i) (projMargin inst r P Qmat sol i))
            (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j))) := by
    have hcancel_yb := q_sub_add_right_cancel
      (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))
      (sumQ r (fun k => Q.mul (P i k) (projW inst.n Qmat sol.u k)))
      (Q.mul (inst.y i) sol.b)
    have hsub_pq :
        Q.eqv (Q.sub (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))
                     (sumQ r (fun k => Q.mul (P i k) (projW inst.n Qmat sol.u k))))
              (Q.sub (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))
                     (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j)))) := by
      have hn : Q.eqv (Q.neg (sumQ r (fun k => Q.mul (P i k) (projW inst.n Qmat sol.u k))))
                      (Q.neg (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j)))) := by
        simp only [Q.eqv, Q.neg]
        have h := hPQ_swap
        unfold Q.eqv at h
        rw [Int.neg_mul, Int.neg_mul, h]
      exact q_eqv_add _ _ _ _ (q_eqv_refl _) hn
    have hsub_sum := q_eqv_symm _ _ (sumQ_sub inst.n (fun j => Q.mul (inst.A i j) (sol.u j))
                       (fun j => Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j)))
    have hsub_pt :
        Q.eqv (sumQ inst.n (fun j => Q.sub (Q.mul (inst.A i j) (sol.u j))
                                          (Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j))))
              (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j))) := by
      suffices ∀ t,
        Q.eqv (sumQ t (fun j => Q.sub (Q.mul (inst.A i j) (sol.u j))
                                      (Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j))))
              (sumQ t (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j))) from this inst.n
      intro t; induction t with
      | zero => exact q_eqv_refl Q.zero
      | succ j ihj =>
        unfold sumQ
        have hj : Q.eqv (Q.sub (Q.mul (inst.A i j) (sol.u j))
                               (Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j)))
                        (Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j)) := by
          have c1 : Q.eqv (Q.mul (inst.A i j) (sol.u j)) (Q.mul (sol.u j) (inst.A i j)) := by simp only [Q.eqv, Q.mul]; ac_rfl
          have c2 : Q.eqv (Q.neg (Q.mul (sumQ r (fun k => Q.mul (P i k) (Qmat k j))) (sol.u j)))
                          (Q.neg (Q.mul (sol.u j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j))))) := by
            simp only [Q.eqv, Q.mul, Q.neg]; rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
          have c3 := q_eqv_add _ _ _ _ c1 c2
          have c4 := q_eqv_symm _ _ (q_mul_sub_left (sol.u j) (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j))))
          have c5 : Q.eqv (Q.mul (sol.u j) (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))))
                          (Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j)) := by
            simp only [Q.eqv, Q.mul]; ac_rfl
          exact q_eqv_trans _ _ _ c3 (q_eqv_trans _ _ _ c4 c5)
        exact q_eqv_add _ _ _ _ ihj hj
    exact q_eqv_trans _ _ _ hcancel_yb (q_eqv_trans _ _ _ hsub_pq (q_eqv_trans _ _ _ hsub_sum hsub_pt))
  have hup_sum :
      Q.le (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j)))
           delta := by
    have h1 : Q.le (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j)))
                   (sumQ inst.n (fun j => Q.mul eps (Q.abs (sol.u j)))) := by
      apply sumQ_le; intro j hj
      exact (q_abs_mul_le _ (sol.u j) eps (hres j hj)).2
    exact q_le_trans _ _ _ h1 hsum_eps
  have hlo_sum :
      Q.le (Q.neg delta)
           (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j))) := by
    have h1 : Q.le (sumQ inst.n (fun j => Q.neg (Q.mul eps (Q.abs (sol.u j)))))
                   (sumQ inst.n (fun j => Q.mul (Q.sub (inst.A i j) (sumQ r (fun k => Q.mul (P i k) (Qmat k j)))) (sol.u j))) := by
      apply sumQ_le; intro j hj
      exact (q_abs_mul_le _ (sol.u j) eps (hres j hj)).1
    have h2 : Q.le (Q.neg delta) (Q.neg (sumQ inst.n (fun j => Q.mul eps (Q.abs (sol.u j))))) :=
      q_neg_le_neg _ _ hsum_eps
    have h3 := q_eqv_symm _ _ (sumQ_neg inst.n (fun j => Q.mul eps (Q.abs (sol.u j))))
    exact q_le_trans _ _ _ h2 (q_le_trans _ _ _ (q_eqv_le _ _ h3) h1)
  constructor
  · have h1 := q_le_trans _ _ _ hlo_sum (q_eqv_le _ _ (q_eqv_symm _ _ hdiff_eq))
    have h2 := q_add_le_add _ _ _ _ (q_le_refl (projMargin inst r P Qmat sol i)) h1
    exact q_le_trans _ _ _ h2 (q_eqv_le _ _ (q_add_sub_cancel _ _))
  · have h1 := q_le_trans _ _ _ (q_eqv_le _ _ hdiff_eq) hup_sum
    have h2 := q_add_le_add _ _ _ _ (q_le_refl (projMargin inst r P Qmat sol i)) h1
    exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_add_sub_cancel _ _))) h2

theorem root_box_dual_sound (n : Nat) (nu pm : Nat → Q) (dom target : Q)
    (hnu : ∀ i, i < n → Q.le Q.zero (nu i))
    (hpm : ∀ i, i < n → Q.le dom (pm i))
    (hstat : Q.eqv (sumQ n (fun i => Q.mul (nu i) (pm i))) target) :
    Q.le (Q.mul dom (sumQ n nu)) target := by
  have h1 : Q.le (sumQ n (fun i => Q.mul (nu i) dom)) (sumQ n (fun i => Q.mul (nu i) (pm i))) := by
    apply sumQ_le; intro i hi
    exact q_mul_le_mul_left (nu i) dom (pm i) (hnu i hi) (hpm i hi)
  have h2 := sumQ_mul_right n nu dom
  have h3 : Q.eqv (Q.mul dom (sumQ n nu)) (Q.mul (sumQ n nu) dom) := by simp only [Q.eqv, Q.mul]; ac_rfl
  exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_trans _ _ _ h3 (q_eqv_symm _ _ h2))) (q_le_trans _ _ _ h1 (q_eqv_le _ _ hstat))

theorem gauge_l1_sound (inst : SVMInstance) (sol : SVMSolution)
    (r : Nat) (Qmat : Nat → Nat → Q) (g : Nat → Q)
    (hfeas : Feasible inst sol)
    (hg : ∀ j, j < inst.n → Q.le (Q.abs (sumQ r (fun k => Q.mul (g k) (Qmat k j)))) (inst.cs j)) :
    Q.le (sumQ r (fun k => Q.mul (g k) (projW inst.n Qmat sol.u k)))
         (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
  have hswap :
      Q.eqv (sumQ r (fun k => Q.mul (g k) (projW inst.n Qmat sol.u k)))
            (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (g k) (Qmat k j))) (sol.u j))) := by
    have h1 : Q.eqv (sumQ r (fun k => Q.mul (g k) (sumQ inst.n (fun j => Q.mul (Qmat k j) (sol.u j)))))
                    (sumQ r (fun k => sumQ inst.n (fun j => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j)))) := by
      suffices ∀ m, Q.eqv (sumQ m (fun k => Q.mul (g k) (sumQ inst.n (fun j => Q.mul (Qmat k j) (sol.u j)))))
                          (sumQ m (fun k => sumQ inst.n (fun j => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j)))) from this r
      intro m; induction m with
      | zero => exact q_eqv_refl Q.zero
      | succ k ih =>
        unfold sumQ
        have hk1 := q_eqv_symm _ _ (sumQ_mul_left inst.n (g k) (fun j => Q.mul (Qmat k j) (sol.u j)))
        have hk2 : Q.eqv (sumQ inst.n (fun j => Q.mul (g k) (Q.mul (Qmat k j) (sol.u j))))
                         (sumQ inst.n (fun j => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j))) := by
          suffices ∀ t, Q.eqv (sumQ t (fun j => Q.mul (g k) (Q.mul (Qmat k j) (sol.u j))))
                              (sumQ t (fun j => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j))) from this inst.n
          intro t; induction t with
          | zero => exact q_eqv_refl Q.zero
          | succ j ihj =>
            unfold sumQ
            exact q_eqv_add _ _ _ _ ihj (q_eqv_symm _ _ (q_mul_assoc (g k) (Qmat k j) (sol.u j)))
        exact q_eqv_add _ _ _ _ ih (q_eqv_trans _ _ _ hk1 hk2)
    have h2 := sumQ_swap r inst.n (fun k j => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j))
    have h3 : Q.eqv (sumQ inst.n (fun j => sumQ r (fun k => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j))))
                    (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (g k) (Qmat k j))) (sol.u j))) := by
      suffices ∀ t, Q.eqv (sumQ t (fun j => sumQ r (fun k => Q.mul (Q.mul (g k) (Qmat k j)) (sol.u j))))
                          (sumQ t (fun j => Q.mul (sumQ r (fun k => Q.mul (g k) (Qmat k j))) (sol.u j))) from this inst.n
      intro t; induction t with
      | zero => exact q_eqv_refl Q.zero
      | succ j ihj =>
        unfold sumQ
        exact q_eqv_add _ _ _ _ ihj (sumQ_mul_right r (fun k => Q.mul (g k) (Qmat k j)) (sol.u j))
    exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)
  have hle :
      Q.le (sumQ inst.n (fun j => Q.mul (sumQ r (fun k => Q.mul (g k) (Qmat k j))) (sol.u j)))
           (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
    apply sumQ_le; intro j hj
    have h1 := q_mul_le_abs_mul (sumQ r (fun k => Q.mul (g k) (Qmat k j))) (sol.u j) (sol.s j)
                 (hfeas.2.1 j hj).1 (hfeas.2.1 j hj).2
    have h2 : Q.le (Q.mul (Q.abs (sumQ r (fun k => Q.mul (g k) (Qmat k j)))) (sol.s j))
                   (Q.mul (inst.cs j) (sol.s j)) := by
      have hc := q_mul_le_mul_left (sol.s j) _ (inst.cs j) (hfeas.1 j hj) (hg j hj)
      have c1 : Q.eqv (Q.mul (Q.abs (sumQ r (fun k => Q.mul (g k) (Qmat k j)))) (sol.s j))
                      (Q.mul (sol.s j) (Q.abs (sumQ r (fun k => Q.mul (g k) (Qmat k j))))) := by simp only [Q.eqv, Q.mul]; ac_rfl
      have c2 : Q.eqv (Q.mul (sol.s j) (inst.cs j)) (Q.mul (inst.cs j) (sol.s j)) := by simp only [Q.eqv, Q.mul]; ac_rfl
      exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
    exact q_le_trans _ _ _ h1 h2
  exact q_le_trans _ _ _ (q_eqv_le _ _ hswap) hle

/-! #### 6.3 Exact Raw-MPS Incumbent-Cell Closure Lemma -/

def incDualRowVal (inst : SVMInstance) (z1 : Nat → Bool) (alpha : Nat → Q) (i : Nat) : Q :=
  if z1 i then Q.sub (inst.cz i) (Q.mul (Q.sub inst.bigM Q.one) (alpha i)) else alpha i

theorem incumbent_cell_closure_sound (inst : SVMInstance) (sol : SVMSolution)
    (z1 : Nat → Bool) (alpha : Nat → Q)
    (hfeas : Feasible inst sol)
    (hcx : ∀ i, i < inst.n → Q.le Q.zero (inst.cx i))
    (halpha_nn : ∀ i, i < inst.n → Q.le Q.zero (alpha i))
    (halpha_ub : ∀ i, i < inst.n → Q.le (alpha i) (inst.cx i))
    (hdual_A : ∀ j, j < inst.n → Q.le (Q.abs (sumQ inst.n (fun i => Q.mul (alpha i) (inst.A i j)))) (inst.cs j))
    (hdual_y : Q.eqv (sumQ inst.n (fun i => Q.mul (alpha i) (inst.y i))) Q.zero)
    (hz1_forced : ∀ i, i < inst.n → z1 i = true → Q.lt (margin inst sol i) (Q.ofInt (-1)))
    (hz0_safe : ∀ i, i < inst.n → z1 i = false →
      Q.le (Q.mul (alpha i) (Q.sub Q.one (margin inst sol i))) (inst.cz i)) :
    Q.le (sumQ inst.n (incDualRowVal inst z1 alpha)) (svmObj inst sol) := by
  have hrow_pt : ∀ i, i < inst.n →
      Q.le (Q.sub (incDualRowVal inst z1 alpha i) (Q.mul (alpha i) (margin inst sol i)))
           (rowCost inst sol i) := by
    intro i hi
    unfold incDualRowVal rowCost
    cases hz1b : z1 i with
    | true =>
      simp
      have hsolz1 : sol.z i = 1 := feasible_forced_z1 inst sol i hfeas hi (hz1_forced i hi hz1b)
      have hex := feasible_z1_excess inst sol i hfeas hi hsolz1
      have h1 := q_mul_le_mul_left (alpha i) _ (sol.xi i) (halpha_nn i hi) hex
      have h2 : Q.le (Q.mul (alpha i) (sol.xi i)) (Q.mul (inst.cx i) (sol.xi i)) := by
        have hc := q_mul_le_mul_left (sol.xi i) (alpha i) (inst.cx i) (hfeas.2.2.1 i hi).1 (halpha_ub i hi)
        have c1 : Q.eqv (Q.mul (alpha i) (sol.xi i)) (Q.mul (sol.xi i) (alpha i)) := by simp only [Q.eqv, Q.mul]; ac_rfl
        have c2 : Q.eqv (Q.mul (sol.xi i) (inst.cx i)) (Q.mul (inst.cx i) (sol.xi i)) := by simp only [Q.eqv, Q.mul]; ac_rfl
        exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
      have h4 := q_add_le_add _ _ _ _ (q_le_trans _ _ _ h1 h2) (q_le_refl (inst.cz i))
      have hcz_eq : Q.eqv (Q.add (Q.mul (inst.cx i) (sol.xi i)) (inst.cz i))
                          (Q.add (Q.mul (inst.cx i) (sol.xi i)) (Q.mul (inst.cz i) (Q.ofInt (sol.z i)))) := by
        rw [hsolz1]; exact q_eqv_add _ _ _ _ (q_eqv_refl _) (q_eqv_symm _ _ (q_mul_one_right (inst.cz i)))
      have hL_eq :
          Q.eqv (Q.sub (Q.sub (inst.cz i) (Q.mul (Q.sub inst.bigM Q.one) (alpha i)))
                       (Q.mul (alpha i) (margin inst sol i)))
                (Q.add (Q.mul (alpha i) (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))) (inst.cz i)) := by
        have e1 := q_mul_sub_left (alpha i) (Q.sub Q.one inst.bigM) (margin inst sol i)
        have e2 : Q.eqv (Q.mul (alpha i) (Q.sub Q.one inst.bigM))
                        (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i))) := by
          have c1 : Q.eqv (Q.mul (alpha i) (Q.sub Q.one inst.bigM)) (Q.mul (Q.sub Q.one inst.bigM) (alpha i)) := by
            simp only [Q.eqv, Q.mul]; ac_rfl
          have c2 := q_eqv_mul_right _ _ (alpha i) (q_eqv_symm _ _ (q_neg_sub_flip inst.bigM Q.one))
          have c3 : Q.eqv (Q.mul (Q.neg (Q.sub inst.bigM Q.one)) (alpha i)) (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i))) := by
            simp only [Q.eqv, Q.mul, Q.neg]; rw [Int.neg_mul]
          exact q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ c2 c3)
        have e3 := q_eqv_trans _ _ _ e1 (q_eqv_add _ _ _ _ e2 (q_eqv_refl _))
        have e4 := q_eqv_add _ _ _ _ e3 (q_eqv_refl (inst.cz i))
        have e5 : Q.eqv (Q.sub (Q.sub (inst.cz i) (Q.mul (Q.sub inst.bigM Q.one) (alpha i)))
                               (Q.mul (alpha i) (margin inst sol i)))
                        (Q.add (Q.sub (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i)))
                                      (Q.mul (alpha i) (margin inst sol i)))
                               (inst.cz i)) := by
          unfold Q.sub
          have c1 := q_add_comm (inst.cz i) (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i)))
          have c2 := q_eqv_add _ _ _ _ c1 (q_eqv_refl (Q.neg (Q.mul (alpha i) (margin inst sol i))))
          have c3 := q_add_assoc (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i))) (inst.cz i) (Q.neg (Q.mul (alpha i) (margin inst sol i)))
          have c4 := q_eqv_add _ _ _ _ (q_eqv_refl (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i)))) (q_add_comm (inst.cz i) (Q.neg (Q.mul (alpha i) (margin inst sol i))))
          have c5 := q_eqv_symm _ _ (q_add_assoc (Q.neg (Q.mul (Q.sub inst.bigM Q.one) (alpha i))) (Q.neg (Q.mul (alpha i) (margin inst sol i))) (inst.cz i))
          exact q_eqv_trans _ _ _ c2 (q_eqv_trans _ _ _ c3 (q_eqv_trans _ _ _ c4 c5))
        exact q_eqv_trans _ _ _ e5 (q_eqv_symm _ _ e4)
      exact q_le_trans _ _ _ (q_eqv_le _ _ hL_eq) (q_le_trans _ _ _ h4 (q_eqv_le _ _ hcz_eq))
    | false =>
      simp
      have hL_eq : Q.eqv (Q.sub (alpha i) (Q.mul (alpha i) (margin inst sol i)))
                         (Q.mul (alpha i) (Q.sub Q.one (margin inst sol i))) := by
        have e1 := q_mul_sub_left (alpha i) Q.one (margin inst sol i)
        have e2 := q_eqv_add _ _ _ _ (q_mul_one_right (alpha i)) (q_eqv_refl (Q.neg (Q.mul (alpha i) (margin inst sol i))))
        exact q_eqv_symm _ _ (q_eqv_trans _ _ _ e1 e2)
      cases hfeas.2.2.2.1 i hi with
      | inl hz0 =>
        have hhinge := feasible_z0_hinge inst sol i hfeas hi hz0
        have h1 := q_mul_le_mul_left (alpha i) _ (sol.xi i) (halpha_nn i hi) hhinge
        have h2 : Q.le (Q.mul (alpha i) (sol.xi i)) (Q.mul (inst.cx i) (sol.xi i)) := by
          have hc := q_mul_le_mul_left (sol.xi i) (alpha i) (inst.cx i) (hfeas.2.2.1 i hi).1 (halpha_ub i hi)
          have c1 : Q.eqv (Q.mul (alpha i) (sol.xi i)) (Q.mul (sol.xi i) (alpha i)) := by simp only [Q.eqv, Q.mul]; ac_rfl
          have c2 : Q.eqv (Q.mul (sol.xi i) (inst.cx i)) (Q.mul (inst.cx i) (sol.xi i)) := by simp only [Q.eqv, Q.mul]; ac_rfl
          exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ c2))
        have h3 : Q.eqv (Q.mul (inst.cx i) (sol.xi i))
                        (Q.add (Q.mul (inst.cx i) (sol.xi i)) (Q.mul (inst.cz i) (Q.ofInt (sol.z i)))) := by
          rw [hz0]
          exact q_eqv_symm _ _ (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_mul_zero_right (inst.cz i))) (q_add_zero_right _))
        exact q_le_trans _ _ _ (q_eqv_le _ _ hL_eq) (q_le_trans _ _ _ h1 (q_le_trans _ _ _ h2 (q_eqv_le _ _ h3)))
      | inr hz1 =>
        have hsafe := hz0_safe i hi hz1b
        have hxi_nn := q_mul_nonneg _ _ (hcx i hi) (hfeas.2.2.1 i hi).1
        have hcz_eq : Q.eqv (inst.cz i) (Q.mul (inst.cz i) (Q.ofInt (sol.z i))) := by
          rw [hz1]; exact q_eqv_symm _ _ (q_mul_one_right (inst.cz i))
        have h1 := q_add_le_add Q.zero _ (inst.cz i) _ hxi_nn (q_eqv_le _ _ hcz_eq)
        have h2 := q_eqv_le _ _ (q_eqv_symm _ _ (q_add_zero_left (inst.cz i)))
        exact q_le_trans _ _ _ (q_eqv_le _ _ hL_eq) (q_le_trans _ _ _ hsafe (q_le_trans _ _ _ h2 h1))
  have hsum_rows :
      Q.le (Q.sub (sumQ inst.n (incDualRowVal inst z1 alpha))
                  (sumQ inst.n (fun i => Q.mul (alpha i) (margin inst sol i))))
           (Q.add (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)))
                  (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i))))) := by
    have h1 : Q.le (sumQ inst.n (fun i => Q.sub (incDualRowVal inst z1 alpha i) (Q.mul (alpha i) (margin inst sol i))))
                   (sumQ inst.n (rowCost inst sol)) := sumQ_le inst.n _ _ hrow_pt
    have h2 := sumQ_sub inst.n (incDualRowVal inst z1 alpha) (fun i => Q.mul (alpha i) (margin inst sol i))
    have h3 := sumQ_add inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)) (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i)))
    exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ h2)) (q_le_trans _ _ _ h1 (q_eqv_le _ _ h3))
  have hmargin_le_s :
      Q.le (sumQ inst.n (fun i => Q.mul (alpha i) (margin inst sol i)))
           (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
    have hsplit :
        Q.eqv (sumQ inst.n (fun i => Q.mul (alpha i) (margin inst sol i)))
              (Q.add (sumQ inst.n (fun i => Q.mul (alpha i) (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))))
                     (sumQ inst.n (fun i => Q.mul (alpha i) (Q.mul (inst.y i) sol.b)))) := by
      have hp : Q.eqv (sumQ inst.n (fun i => Q.mul (alpha i) (margin inst sol i)))
                      (sumQ inst.n (fun i => Q.add (Q.mul (alpha i) (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                                                   (Q.mul (alpha i) (Q.mul (inst.y i) sol.b)))) := by
        suffices ∀ t, Q.eqv (sumQ t (fun i => Q.mul (alpha i) (margin inst sol i)))
                            (sumQ t (fun i => Q.add (Q.mul (alpha i) (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j))))
                                                    (Q.mul (alpha i) (Q.mul (inst.y i) sol.b)))) from this inst.n
        intro t; induction t with
        | zero => exact q_eqv_refl Q.zero
        | succ k ihk => unfold sumQ; exact q_eqv_add _ _ _ _ ihk (q_mul_add_left _ _ _)
      exact q_eqv_trans _ _ _ hp (sumQ_add inst.n _ _)
    have hb_zero : Q.eqv (sumQ inst.n (fun i => Q.mul (alpha i) (Q.mul (inst.y i) sol.b))) Q.zero := by
      have h1 : Q.eqv (sumQ inst.n (fun i => Q.mul (alpha i) (Q.mul (inst.y i) sol.b)))
                      (sumQ inst.n (fun i => Q.mul (Q.mul (alpha i) (inst.y i)) sol.b)) := by
        suffices ∀ t, Q.eqv (sumQ t (fun i => Q.mul (alpha i) (Q.mul (inst.y i) sol.b)))
                            (sumQ t (fun i => Q.mul (Q.mul (alpha i) (inst.y i)) sol.b)) from this inst.n
        intro t; induction t with
        | zero => exact q_eqv_refl Q.zero
        | succ k ihk => unfold sumQ; exact q_eqv_add _ _ _ _ ihk (q_eqv_symm _ _ (q_mul_assoc _ _ _))
      have h2 := sumQ_mul_right inst.n (fun i => Q.mul (alpha i) (inst.y i)) sol.b
      have h3 := q_eqv_mul_right _ _ sol.b hdual_y
      exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 (q_eqv_trans _ _ _ h3 (q_mul_zero_left sol.b)))
    have hA_le : Q.le (sumQ inst.n (fun i => Q.mul (alpha i) (sumQ inst.n (fun j => Q.mul (inst.A i j) (sol.u j)))))
                      (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) :=
      gauge_l1_sound inst sol inst.n inst.A alpha hfeas hdual_A
    have hcomb := q_eqv_trans _ _ _ hsplit (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) hb_zero) (q_add_zero_right _))
    exact q_le_trans _ _ _ (q_eqv_le _ _ hcomb) hA_le
  have htot := q_add_le_add _ _ _ _ hmargin_le_s hsum_rows
  have hL_cancel := q_add_sub_cancel (sumQ inst.n (fun i => Q.mul (alpha i) (margin inst sol i)))
                                     (sumQ inst.n (incDualRowVal inst z1 alpha))
  have hR_assoc : Q.eqv (Q.add (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j)))
                               (Q.add (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)))
                                      (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i))))))
                        (svmObj inst sol) :=
    q_eqv_symm _ _ (q_add_assoc _ _ _)
  exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ hL_cancel)) (q_le_trans _ _ _ htot (q_eqv_le _ _ hR_assoc))

/-! #### 6.4 Exact R^d Box-Partition Tree Induction and Primal-Dual Global Optimality Closure -/

def InBox (d : Nat) (lo hi v : Nat → Q) : Prop :=
  ∀ c, c < d → Q.le (lo c) (v c) ∧ Q.le (v c) (hi c)

def setCoord (f : Nat → Q) (c : Nat) (val : Q) (k : Nat) : Q :=
  if k = c then val else f k

theorem box_split_complete (d c : Nat) (lo hi v : Nat → Q) (thresh : Q)
    (hin : InBox d lo hi v) :
    InBox d lo (setCoord hi c thresh) v ∨ InBox d (setCoord lo c thresh) hi v := by
  cases q_le_total (v c) thresh with
  | inl hle =>
    left
    intro k hk
    unfold setCoord
    split
    · rename_i hkc; subst hkc; exact ⟨(hin k hk).1, hle⟩
    · exact hin k hk
  | inr hge =>
    right
    intro k hk
    unfold setCoord
    split
    · rename_i hkc; subst hkc; exact ⟨hge, (hin k hk).2⟩
    · exact hin k hk

inductive BoxTree where
  | leaf : BoxTree
  | split (coord : Nat) (thresh : Q) (left right : BoxTree) : BoxTree

def BoxTreeValid (inst : SVMInstance) (d : Nat) (proj : SVMSolution → Nat → Q) (T : Q)
    (lo hi : Nat → Q) : BoxTree → Prop
  | BoxTree.leaf =>
      ∀ sol, Feasible inst sol → Q.le (svmObj inst sol) T → InBox d lo hi (proj sol) → Q.le T (svmObj inst sol)
  | BoxTree.split coord thresh left right =>
      coord < d ∧
      BoxTreeValid inst d proj T lo (setCoord hi coord thresh) left ∧
      BoxTreeValid inst d proj T (setCoord lo coord thresh) hi right

theorem box_tree_induction (inst : SVMInstance) (d : Nat) (proj : SVMSolution → Nat → Q) (T : Q)
    (lo hi : Nat → Q) (t : BoxTree)
    (hvalid : BoxTreeValid inst d proj T lo hi t) :
    ∀ sol, Feasible inst sol → Q.le (svmObj inst sol) T → InBox d lo hi (proj sol) → Q.le T (svmObj inst sol) := by
  induction t generalizing lo hi with
  | leaf => exact hvalid
  | split coord thresh left right ihl ihr =>
    intro sol hfeas hobj hin
    cases box_split_complete d coord lo hi (proj sol) thresh hin with
    | inl hL => exact ihl lo (setCoord hi coord thresh) hvalid.2.1 sol hfeas hobj hL
    | inr hR => exact ihr (setCoord lo coord thresh) hi hvalid.2.2 sol hfeas hobj hR

theorem box_tree_global_bound (inst : SVMInstance) (d : Nat) (proj : SVMSolution → Nat → Q) (T : Q)
    (rootLo rootHi : Nat → Q) (t : BoxTree)
    (hroot : ∀ sol, Feasible inst sol → Q.le (svmObj inst sol) T → InBox d rootLo rootHi (proj sol))
    (hvalid : BoxTreeValid inst d proj T rootLo rootHi t) :
    ∀ sol, Feasible inst sol → Q.le T (svmObj inst sol) := by
  intro sol hfeas
  cases q_le_total (svmObj inst sol) T with
  | inl hle => exact box_tree_induction inst d proj T rootLo rootHi t hvalid sol hfeas hle (hroot sol hfeas hle)
  | inr hge => exact hge

theorem exact_primal_dual_optimality (inst : SVMInstance) (solStar : SVMSolution) (T : Q)
    (hdual : ∀ sol, Feasible inst sol → Q.le T (svmObj inst sol))
    (hprimal : Feasible inst solStar)
    (htight : Q.eqv (svmObj inst solStar) T) :
    Feasible inst solStar ∧ (∀ sol, Feasible inst sol → Q.le (svmObj inst solStar) (svmObj inst sol)) := by
  refine ⟨hprimal, ?_⟩
  intro sol hfeas
  exact q_le_trans _ T _ (q_eqv_le _ _ htight) (hdual sol hfeas)

/-! #### 6.5 Composed End-to-End v2 Box-Partition Certificate Soundness -/

theorem q_lt_of_le_of_lt (a b c : Q) (hab : Q.le a b) (hbc : Q.lt b c) : Q.lt a c := by
  unfold Q.le Q.lt at *
  have h1 : a.n * b.d * c.d ≤ b.n * a.d * c.d :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hd)
  have h2 : b.n * c.d * a.d < c.n * b.d * a.d :=
    Int.mul_lt_mul_of_pos_right hbc a.hd
  have h3 : a.n * c.d * b.d < c.n * a.d * b.d := by
    have e1 : a.n * c.d * b.d = a.n * b.d * c.d := by ac_rfl
    have e2 : b.n * a.d * c.d = b.n * c.d * a.d := by ac_rfl
    have e3 : c.n * b.d * a.d = c.n * a.d * b.d := by ac_rfl
    rw [e1, ← e3]
    exact Int.lt_of_le_of_lt h1 (by rw [e2]; exact h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hd)

theorem q_eqv_mul_left (c a b : Q) (hab : Q.eqv a b) : Q.eqv (Q.mul c a) (Q.mul c b) := by
  have h1 : Q.eqv (Q.mul c a) (Q.mul a c) := by simp only [Q.eqv, Q.mul]; ac_rfl
  have h2 := q_eqv_mul_right a b c hab
  have h3 : Q.eqv (Q.mul b c) (Q.mul c b) := by simp only [Q.eqv, Q.mul]; ac_rfl
  exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)

theorem q_eqv_neg (a b : Q) (hab : Q.eqv a b) : Q.eqv (Q.neg a) (Q.neg b) := by
  simp only [Q.eqv, Q.neg] at *
  rw [Int.neg_mul, Int.neg_mul, hab]

theorem q_eqv_sub (a b c d : Q) (hab : Q.eqv a b) (hcd : Q.eqv c d) :
    Q.eqv (Q.sub a c) (Q.sub b d) :=
  q_eqv_add a b (Q.neg c) (Q.neg d) hab (q_eqv_neg c d hcd)

theorem sumQ_eqv (n : Nat) (f g : Nat → Q) (h : ∀ i, i < n → Q.eqv (f i) (g i)) :
    Q.eqv (sumQ n f) (sumQ n g) := by
  induction n with
  | zero => exact q_eqv_refl Q.zero
  | succ k ih =>
    unfold sumQ
    exact q_eqv_add _ _ _ _
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))

theorem sumQ_indicator_one (d c : Nat) (f : Nat → Q) (hc : c < d) :
    Q.eqv (sumQ d (fun k => Q.mul (if k = c then Q.one else Q.zero) (f k))) (f c) := by
  induction d with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    unfold sumQ
    cases Nat.decEq m c with
    | isTrue hmc =>
      subst hmc
      have hpre : Q.eqv (sumQ m (fun k => Q.mul (if k = m then Q.one else Q.zero) (f k))) Q.zero := by
        have hz : ∀ k, k < m → Q.eqv (Q.mul (if k = m then Q.one else Q.zero) (f k)) Q.zero := by
          intro k hk
          have hne : k ≠ m := Nat.ne_of_lt hk
          simp [hne]
          exact q_mul_zero_left (f k)
        exact q_eqv_trans _ _ _ (sumQ_eqv m _ (fun _ => Q.zero) hz) (sumQ_zero_all m)
      have hlast : Q.eqv (Q.mul (if m = m then Q.one else Q.zero) (f m)) (f m) := by
        simp; exact q_mul_one_left (f m)
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ hpre hlast) (q_add_zero_left (f m))
    | isFalse hne =>
      have hcm : c < m := by omega
      have hpre := ih hcm
      have hlast : Q.eqv (Q.mul (if m = c then Q.one else Q.zero) (f m)) Q.zero := by
        simp [hne]; exact q_mul_zero_left (f m)
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ hpre hlast) (q_add_zero_right (f c))

theorem sumQ_indicator_neg_one (d c : Nat) (f : Nat → Q) (hc : c < d) :
    Q.eqv (sumQ d (fun k => Q.mul (if k = c then Q.neg Q.one else Q.zero) (f k))) (Q.neg (f c)) := by
  have hneg_each : ∀ k, k < d →
      Q.eqv (Q.mul (if k = c then Q.neg Q.one else Q.zero) (f k))
            (Q.neg (Q.mul (if k = c then Q.one else Q.zero) (f k))) := by
    intro k _
    split
    · simp only [Q.eqv, Q.mul, Q.neg, Q.one]; rw [Int.neg_mul, Int.neg_mul]
    · simp only [Q.eqv, Q.mul, Q.neg, Q.zero]; simp
  have h1 := sumQ_eqv d _ _ hneg_each
  have h2 := sumQ_neg d (fun k => Q.mul (if k = c then Q.one else Q.zero) (f k))
  have h3 := q_eqv_neg _ _ (sumQ_indicator_one d c f hc)
  exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)

def boxTermMin (a lo hi : Q) : Q :=
  Q.min (Q.mul a lo) (Q.mul a hi)

def boxTermMax (a lo hi : Q) : Q :=
  Q.max (Q.mul a lo) (Q.mul a hi)

def boxLinMin (d : Nat) (a lo hi : Nat → Q) : Q :=
  sumQ d (fun k => boxTermMin (a k) (lo k) (hi k))

def boxLinMax (d : Nat) (a lo hi : Nat → Q) : Q :=
  sumQ d (fun k => boxTermMax (a k) (lo k) (hi k))

theorem q_mul_in_interval (a lo hi x : Q) (hlo : Q.le lo x) (hhi : Q.le x hi) :
    Q.le (boxTermMin a lo hi) (Q.mul a x) ∧ Q.le (Q.mul a x) (boxTermMax a lo hi) := by
  cases q_le_total Q.zero a with
  | inl ha_nn =>
    have h1 : Q.le (Q.mul a lo) (Q.mul a x) := q_mul_le_mul_left a lo x ha_nn hlo
    have h2 : Q.le (Q.mul a x) (Q.mul a hi) := q_mul_le_mul_left a x hi ha_nn hhi
    exact ⟨q_le_trans _ _ _ (q_min_le_left _ _) h1, q_le_trans _ _ _ h2 (q_max_ge_right _ _)⟩
  | inr ha_np =>
    have hna_nn : Q.le Q.zero (Q.neg a) := by
      have h0 := q_neg_le_neg a Q.zero ha_np
      have hz : Q.eqv (Q.neg Q.zero) Q.zero := by simp only [Q.eqv, Q.neg, Q.zero]; decide
      exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ hz)) h0
    have hflip : ∀ u v, Q.le u v → Q.le (Q.mul a v) (Q.mul a u) := by
      intro u v huv
      have hm := q_mul_le_mul_left (Q.neg a) u v hna_nn huv
      have hn := q_neg_le_neg _ _ hm
      have eL : Q.eqv (Q.mul a v) (Q.neg (Q.mul (Q.neg a) v)) := by
        simp only [Q.eqv, Q.mul, Q.neg, Int.neg_mul, Int.neg_neg]
      have eR : Q.eqv (Q.neg (Q.mul (Q.neg a) u)) (Q.mul a u) := by
        simp only [Q.eqv, Q.mul, Q.neg, Int.neg_mul, Int.neg_neg]
      exact q_le_trans _ _ _ (q_eqv_le _ _ eL) (q_le_trans _ _ _ hn (q_eqv_le _ _ eR))
    have h1 : Q.le (Q.mul a hi) (Q.mul a x) := hflip x hi hhi
    have h2 : Q.le (Q.mul a x) (Q.mul a lo) := hflip lo x hlo
    exact ⟨q_le_trans _ _ _ (q_min_le_right _ _) h1, q_le_trans _ _ _ h2 (q_max_ge_left _ _)⟩

theorem box_lin_bounds (d : Nat) (a lo hi v : Nat → Q) (hin : InBox d lo hi v) :
    Q.le (boxLinMin d a lo hi) (sumQ d (fun k => Q.mul (a k) (v k))) ∧
    Q.le (sumQ d (fun k => Q.mul (a k) (v k))) (boxLinMax d a lo hi) := by
  constructor
  · apply sumQ_le; intro k hk
    exact (q_mul_in_interval (a k) (lo k) (hi k) (v k) (hin k hk).1 (hin k hk).2).1
  · apply sumQ_le; intro k hk
    exact (q_mul_in_interval (a k) (lo k) (hi k) (v k) (hin k hk).1 (hin k hk).2).2

structure V2Factor where
  r : Nat
  P : Nat → Nat → Q
  Qmat : Nat → Nat → Q
  eps : Q
  delta : Q

def V2FactorValid (inst : SVMInstance) (fac : V2Factor) (T : Q) : Prop :=
  Q.le Q.two inst.bigM ∧
  (∀ j, j < inst.n → Q.le Q.one (inst.cs j)) ∧
  (∀ i, i < inst.n → Q.le Q.zero (inst.cx i)) ∧
  (∀ i, i < inst.n → Q.le Q.zero (inst.cz i)) ∧
  Q.le Q.zero fac.eps ∧
  (∀ i, i < inst.n → ∀ j, j < inst.n →
    Q.le (Q.abs (Q.sub (inst.A i j) (sumQ fac.r (fun k => Q.mul (fac.P i k) (fac.Qmat k j))))) fac.eps) ∧
  Q.le (Q.mul fac.eps T) fac.delta

def projCoord (inst : SVMInstance) (fac : V2Factor) (sol : SVMSolution) (k : Nat) : Q :=
  if k < fac.r then projW inst.n fac.Qmat sol.u k else sol.b

def projCoeff (inst : SVMInstance) (fac : V2Factor) (i k : Nat) : Q :=
  if k < fac.r then fac.P i k else inst.y i

theorem projMargin_eqv_sum (inst : SVMInstance) (fac : V2Factor) (sol : SVMSolution) (i : Nat) :
    Q.eqv (projMargin inst fac.r fac.P fac.Qmat sol i)
          (sumQ (fac.r + 1) (fun k => Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k))) := by
  unfold projMargin
  change Q.eqv (Q.add (sumQ fac.r (fun k => Q.mul (fac.P i k) (projW inst.n fac.Qmat sol.u k))) (Q.mul (inst.y i) sol.b))
               (Q.add (sumQ fac.r (fun k => Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k))) (Q.mul (projCoeff inst fac i fac.r) (projCoord inst fac sol fac.r)))
  have hpre :
      Q.eqv (sumQ fac.r (fun k => Q.mul (fac.P i k) (projW inst.n fac.Qmat sol.u k)))
            (sumQ fac.r (fun k => Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k))) := by
    apply sumQ_eqv
    intro k hk
    unfold projCoeff projCoord
    simp [hk]
    exact q_eqv_refl _
  have hlast :
      Q.eqv (Q.mul (inst.y i) sol.b)
            (Q.mul (projCoeff inst fac i fac.r) (projCoord inst fac sol fac.r)) := by
    unfold projCoeff projCoord
    simp
    exact q_eqv_refl _
  exact q_eqv_add _ _ _ _ hpre hlast

def boxProjL (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q) (i : Nat) : Q :=
  boxLinMin (fac.r + 1) (projCoeff inst fac i) lo hi

def boxProjU (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q) (i : Nat) : Q :=
  boxLinMax (fac.r + 1) (projCoeff inst fac i) lo hi

def boxMarginL (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q) (i : Nat) : Q :=
  Q.max (Q.sub (Q.ofInt (-1)) inst.bigM) (Q.sub (boxProjL inst fac lo hi i) fac.delta)

def boxMarginU (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q) (i : Nat) : Q :=
  Q.add (boxProjU inst fac lo hi i) fac.delta

theorem box_margin_bounds (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (sol : SVMSolution) (i : Nat)
    (hfac : V2FactorValid inst fac T)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T)
    (hin : InBox (fac.r + 1) lo hi (projCoord inst fac sol))
    (hi_lt : i < inst.n) :
    Q.le (boxMarginL inst fac lo hi i) (margin inst sol i) ∧
    Q.le (margin inst sol i) (boxMarginU inst fac lo hi i) := by
  have hM0 : Q.le Q.zero inst.bigM :=
    q_le_trans Q.zero Q.two inst.bigM (by unfold Q.le Q.zero Q.two; decide) hfac.1
  have hlin := box_lin_bounds (fac.r + 1) (projCoeff inst fac i) lo hi (projCoord inst fac sol) hin
  have hpm_eq := projMargin_eqv_sum inst fac sol i
  have hpm_lo : Q.le (boxProjL inst fac lo hi i) (projMargin inst fac.r fac.P fac.Qmat sol i) :=
    q_le_trans _ _ _ hlin.1 (q_eqv_le _ _ (q_eqv_symm _ _ hpm_eq))
  have hpm_hi : Q.le (projMargin inst fac.r fac.P fac.Qmat sol i) (boxProjU inst fac lo hi i) :=
    q_le_trans _ _ _ (q_eqv_le _ _ hpm_eq) hlin.2
  have hres := rank_residual_absorption inst sol fac.r fac.P fac.Qmat fac.eps fac.delta T i
    hfeas hfac.2.1 hfac.2.2.1 hfac.2.2.2.1 hfac.2.2.2.2.1 (hfac.2.2.2.2.2.1 i hi_lt) hfac.2.2.2.2.2.2 hobj
  have hdom := feasible_margin_ge_domain inst sol i hfeas hi_lt hM0
  have hraw_lo : Q.le (Q.sub (boxProjL inst fac lo hi i) fac.delta) (margin inst sol i) :=
    q_le_trans _ _ _ (q_sub_le_sub _ _ _ _ hpm_lo (q_le_refl fac.delta)) hres.1
  have hraw_hi : Q.le (margin inst sol i) (boxMarginU inst fac lo hi i) :=
    q_le_trans _ _ _ hres.2 (q_add_le_add _ _ _ _ hpm_hi (q_le_refl fac.delta))
  constructor
  · unfold boxMarginL Q.max
    split
    · exact hraw_lo
    · exact hdom
  · exact hraw_hi

structure V2RootBoxCert where
  rootLo : Nat → Q
  rootHi : Nat → Q
  nuLo : Nat → Nat → Q
  nuHi : Nat → Nat → Q

def V2RootBoxValid (inst : SVMInstance) (fac : V2Factor) (rc : V2RootBoxCert) : Prop :=
  ∀ c, c < fac.r + 1 →
    (∀ i, i < inst.n → Q.le Q.zero (rc.nuLo c i)) ∧
    (∀ k, k < fac.r + 1 →
      Q.eqv (sumQ inst.n (fun i => Q.mul (rc.nuLo c i) (projCoeff inst fac i k)))
            (if k = c then Q.one else Q.zero)) ∧
    Q.le (rc.rootLo c)
         (Q.mul (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) fac.delta) (sumQ inst.n (rc.nuLo c))) ∧
    (∀ i, i < inst.n → Q.le Q.zero (rc.nuHi c i)) ∧
    (∀ k, k < fac.r + 1 →
      Q.eqv (sumQ inst.n (fun i => Q.mul (rc.nuHi c i) (projCoeff inst fac i k)))
            (if k = c then Q.neg Q.one else Q.zero)) ∧
    Q.le (Q.neg (rc.rootHi c))
         (Q.mul (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) fac.delta) (sumQ inst.n (rc.nuHi c)))

theorem v2_root_box_sound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (rc : V2RootBoxCert) (sol : SVMSolution)
    (hfac : V2FactorValid inst fac T)
    (hrc : V2RootBoxValid inst fac rc)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T) :
    InBox (fac.r + 1) rc.rootLo rc.rootHi (projCoord inst fac sol) := by
  have hM0 : Q.le Q.zero inst.bigM :=
    q_le_trans Q.zero Q.two inst.bigM (by unfold Q.le Q.zero Q.two; decide) hfac.1
  have hpm_dom : ∀ i, i < inst.n →
      Q.le (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) fac.delta)
           (projMargin inst fac.r fac.P fac.Qmat sol i) := by
    intro i hi
    have hdom := feasible_margin_ge_domain inst sol i hfeas hi hM0
    have hres := rank_residual_absorption inst sol fac.r fac.P fac.Qmat fac.eps fac.delta T i
      hfeas hfac.2.1 hfac.2.2.1 hfac.2.2.2.1 hfac.2.2.2.2.1 (hfac.2.2.2.2.2.1 i hi) hfac.2.2.2.2.2.2 hobj
    have h1 := q_le_trans _ _ _ hdom hres.2
    have h2 := q_add_le_add _ _ (Q.neg fac.delta) (Q.neg fac.delta) h1 (q_le_refl _)
    have h3 : Q.eqv (Q.add (Q.add (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta) (Q.neg fac.delta))
                    (projMargin inst fac.r fac.P fac.Qmat sol i) := by
      have a1 := q_add_assoc (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta (Q.neg fac.delta)
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_add_neg_self _)) (q_add_zero_right _))
    exact q_le_trans _ _ _ h2 (q_eqv_le _ _ h3)
  have hlin_swap : ∀ nu : Nat → Q,
      Q.eqv (sumQ inst.n (fun i => Q.mul (nu i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
            (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (nu i) (projCoeff inst fac i k)))
                                              (projCoord inst fac sol k))) := by
    intro nu
    have h1 : Q.eqv (sumQ inst.n (fun i => Q.mul (nu i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
                    (sumQ inst.n (fun i => sumQ (fac.r + 1) (fun k => Q.mul (Q.mul (nu i) (projCoeff inst fac i k)) (projCoord inst fac sol k)))) := by
      apply sumQ_eqv; intro i _
      have a1 := q_eqv_mul_left (nu i) _ _ (projMargin_eqv_sum inst fac sol i)
      have a2 := q_eqv_symm _ _ (sumQ_mul_left (fac.r + 1) (nu i) (fun k => Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k)))
      have a3 : Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (nu i) (Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k))))
                      (sumQ (fac.r + 1) (fun k => Q.mul (Q.mul (nu i) (projCoeff inst fac i k)) (projCoord inst fac sol k))) := by
        apply sumQ_eqv; intro k _
        exact q_eqv_symm _ _ (q_mul_assoc _ _ _)
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 a3)
    have h2 := sumQ_swap inst.n (fac.r + 1) (fun i k => Q.mul (Q.mul (nu i) (projCoeff inst fac i k)) (projCoord inst fac sol k))
    have h3 : Q.eqv (sumQ (fac.r + 1) (fun k => sumQ inst.n (fun i => Q.mul (Q.mul (nu i) (projCoeff inst fac i k)) (projCoord inst fac sol k))))
                    (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (nu i) (projCoeff inst fac i k))) (projCoord inst fac sol k))) := by
      apply sumQ_eqv; intro k _
      exact sumQ_mul_right inst.n (fun i => Q.mul (nu i) (projCoeff inst fac i k)) (projCoord inst fac sol k)
    exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)
  intro c hc
  have hrc_c := hrc c hc
  constructor
  · have hstat_lo :
        Q.eqv (sumQ inst.n (fun i => Q.mul (rc.nuLo c i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
              (projCoord inst fac sol c) := by
      have s1 := hlin_swap (rc.nuLo c)
      have s2 : Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (rc.nuLo c i) (projCoeff inst fac i k))) (projCoord inst fac sol k)))
                      (sumQ (fac.r + 1) (fun k => Q.mul (if k = c then Q.one else Q.zero) (projCoord inst fac sol k))) := by
        apply sumQ_eqv; intro k hk
        exact q_eqv_mul_right _ _ _ (hrc_c.2.1 k hk)
      exact q_eqv_trans _ _ _ s1 (q_eqv_trans _ _ _ s2 (sumQ_indicator_one (fac.r + 1) c (projCoord inst fac sol) hc))
    have hbd := root_box_dual_sound inst.n (rc.nuLo c) (projMargin inst fac.r fac.P fac.Qmat sol)
      (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) fac.delta) (projCoord inst fac sol c)
      hrc_c.1 hpm_dom hstat_lo
    exact q_le_trans _ _ _ hrc_c.2.2.1 hbd
  · have hstat_hi :
        Q.eqv (sumQ inst.n (fun i => Q.mul (rc.nuHi c i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
              (Q.neg (projCoord inst fac sol c)) := by
      have s1 := hlin_swap (rc.nuHi c)
      have s2 : Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (rc.nuHi c i) (projCoeff inst fac i k))) (projCoord inst fac sol k)))
                      (sumQ (fac.r + 1) (fun k => Q.mul (if k = c then Q.neg Q.one else Q.zero) (projCoord inst fac sol k))) := by
        apply sumQ_eqv; intro k hk
        exact q_eqv_mul_right _ _ _ (hrc_c.2.2.2.2.1 k hk)
      exact q_eqv_trans _ _ _ s1 (q_eqv_trans _ _ _ s2 (sumQ_indicator_neg_one (fac.r + 1) c (projCoord inst fac sol) hc))
    have hbd := root_box_dual_sound inst.n (rc.nuHi c) (projMargin inst fac.r fac.P fac.Qmat sol)
      (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) fac.delta) (Q.neg (projCoord inst fac sol c))
      hrc_c.2.2.2.1 hpm_dom hstat_hi
    have hneg_le : Q.le (Q.neg (rc.rootHi c)) (Q.neg (projCoord inst fac sol c)) :=
      q_le_trans _ _ _ hrc_c.2.2.2.2.2 hbd
    have hflip := q_neg_le_neg _ _ hneg_le
    exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ (q_neg_neg _)))
      (q_le_trans _ _ _ hflip (q_eqv_le _ _ (q_neg_neg _)))

inductive V2EnvKind where
  | zero   : V2EnvKind
  | full   : V2EnvKind
  | hinge  : V2EnvKind
  | chord1 : V2EnvKind
  | chord2 : V2EnvKind

structure V2EnvLeafCert where
  kind : Nat → V2EnvKind
  lam : Nat → Q
  eta : Nat → Q
  mu : Nat → Q
  gamma : Q
  g : Nat → Q

def envRowIntercept (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q)
    (cert : V2EnvLeafCert) (i : Nat) : Q :=
  match cert.kind i with
  | V2EnvKind.zero   => Q.zero
  | V2EnvKind.full   => inst.cz i
  | V2EnvKind.hinge  => cert.lam i
  | V2EnvKind.chord1 => cert.lam i
  | V2EnvKind.chord2 =>
      Q.add (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i)))
            (Q.mul (cert.lam i) (boxMarginU inst fac lo hi i))

def envRowSlope (cert : V2EnvLeafCert) (i : Nat) : Q :=
  match cert.kind i with
  | V2EnvKind.zero   => Q.zero
  | V2EnvKind.full   => Q.zero
  | V2EnvKind.hinge  => cert.lam i
  | V2EnvKind.chord1 => cert.lam i
  | V2EnvKind.chord2 => cert.lam i

def envRowRho (cert : V2EnvLeafCert) (i : Nat) : Q :=
  Q.add (Q.add (envRowSlope cert i) (cert.eta i)) (cert.mu i)

def envRowConst (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q)
    (cert : V2EnvLeafCert) (i : Nat) : Q :=
  Q.sub
    (Q.add (Q.add (envRowIntercept inst fac lo hi cert i)
                  (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM)))
           (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))
    (Q.mul (envRowRho cert i) fac.delta)

def envAggQ (inst : SVMInstance) (fac : V2Factor) (cert : V2EnvLeafCert) (k : Nat) : Q :=
  Q.sub
    (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k)))
    (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero)

def envLeafBound (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q)
    (cert : V2EnvLeafCert) : Q :=
  Q.sub
    (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))
    (boxLinMax (fac.r + 1) (envAggQ inst fac cert) lo hi)

def V2EnvRowValid (inst : SVMInstance) (fac : V2Factor) (lo hi : Nat → Q)
    (cert : V2EnvLeafCert) (i : Nat) : Prop :=
  Q.le Q.zero (cert.eta i) ∧ Q.le (cert.eta i) (inst.cx i) ∧ Q.le Q.zero (cert.mu i) ∧
  match cert.kind i with
  | V2EnvKind.zero => True
  | V2EnvKind.full =>
      Q.le (inst.cz i) (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i)))
  | V2EnvKind.hinge =>
      Q.le Q.zero (cert.lam i) ∧ Q.le (cert.lam i) (inst.cx i) ∧
      Q.le (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginL inst fac lo hi i))) (inst.cz i)
  | V2EnvKind.chord1 =>
      Q.le Q.zero (cert.lam i) ∧
      Q.lt (boxMarginL inst fac lo hi i) Q.one ∧
      Q.le (inst.cz i) (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginL inst fac lo hi i))) ∧
      Q.le (Q.mul (cert.lam i) (Q.sub Q.one (boxMarginL inst fac lo hi i))) (inst.cz i)
  | V2EnvKind.chord2 =>
      Q.le Q.zero (cert.lam i) ∧
      Q.lt (boxMarginL inst fac lo hi i) (boxMarginU inst fac lo hi i) ∧
      Q.le (inst.cz i) (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginL inst fac lo hi i))) ∧
      Q.le (Q.mul (cert.lam i) (Q.sub (boxMarginU inst fac lo hi i) (boxMarginL inst fac lo hi i)))
           (Q.sub (inst.cz i) (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i))))

def V2EnvLeafValid (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (cert : V2EnvLeafCert) : Prop :=
  (∀ i, i < inst.n → V2EnvRowValid inst fac lo hi cert i) ∧
  Q.le Q.zero cert.gamma ∧ Q.le cert.gamma Q.one ∧
  (∀ j, j < inst.n → Q.le (Q.abs (sumQ fac.r (fun k => Q.mul (cert.g k) (fac.Qmat k j)))) (inst.cs j)) ∧
  Q.le T (envLeafBound inst fac lo hi cert)

theorem v2_env_row_sound (inst : SVMInstance) (fac : V2Factor)
    (lo hi : Nat → Q) (cert : V2EnvLeafCert) (i : Nat) (m : Q)
    (hcx : Q.le Q.zero (inst.cx i)) (hcz : Q.le Q.zero (inst.cz i))
    (hrow : V2EnvRowValid inst fac lo hi cert i)
    (hmL : Q.le (boxMarginL inst fac lo hi i) m)
    (hmU : Q.le m (boxMarginU inst fac lo hi i)) :
    Q.le Q.zero (envRowSlope cert i) ∧
    Q.le (Q.sub (envRowIntercept inst fac lo hi cert i) (Q.mul (envRowSlope cert i) m))
         (rampPsi (inst.cx i) (inst.cz i) m) := by
  unfold V2EnvRowValid at hrow
  have hkind := hrow.2.2.2
  unfold envRowSlope envRowIntercept
  cases hk : cert.kind i with
  | zero =>
    constructor
    · exact q_le_refl Q.zero
    · have h0 : Q.eqv (Q.sub Q.zero (Q.mul Q.zero m)) Q.zero := by
        have a1 := q_mul_zero_left m
        have a2 : Q.eqv (Q.neg Q.zero) Q.zero := by simp only [Q.eqv, Q.neg, Q.zero]; decide
        exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl Q.zero) (q_eqv_trans _ _ _ (q_eqv_neg _ _ a1) a2)) (q_add_zero_left Q.zero)
      have hpsi_nn : Q.le Q.zero (rampPsi (inst.cx i) (inst.cz i) m) := by
        unfold rampPsi
        exact q_min_nonneg _ _ hcz (q_mul_nonneg _ _ hcx (q_max_ge_left _ _))
      exact q_le_trans _ _ _ (q_eqv_le _ _ h0) hpsi_nn
  | full =>
    rw [hk] at hkind
    constructor
    · exact q_le_refl Q.zero
    · have hfull := env_full_sound (inst.cx i) (inst.cz i) (boxMarginU inst fac lo hi i) m hcx hkind hmU
      have heq : Q.eqv (Q.sub (inst.cz i) (Q.mul Q.zero m)) (inst.cz i) := by
        have a1 := q_mul_zero_left m
        have a2 : Q.eqv (Q.neg Q.zero) Q.zero := by simp only [Q.eqv, Q.neg, Q.zero]; decide
        exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl _) (q_eqv_trans _ _ _ (q_eqv_neg _ _ a1) a2)) (q_add_zero_right _)
      exact q_le_trans _ _ _ (q_eqv_le _ _ heq) hfull
  | hinge =>
    rw [hk] at hkind
    constructor
    · exact hkind.1
    · have hhinge := env_hinge_sound (inst.cx i) (inst.cz i) (boxMarginL inst fac lo hi i) m (cert.lam i)
        hcx hcz hkind.1 hkind.2.1 hkind.2.2 hmL
      have heq : Q.eqv (Q.sub (cert.lam i) (Q.mul (cert.lam i) m)) (Q.mul (cert.lam i) (Q.sub Q.one m)) := by
        have e1 := q_mul_sub_left (cert.lam i) Q.one m
        have e2 := q_eqv_sub _ _ _ _ (q_mul_one_right (cert.lam i)) (q_eqv_refl (Q.mul (cert.lam i) m))
        exact q_eqv_symm _ _ (q_eqv_trans _ _ _ e1 e2)
      exact q_le_trans _ _ _ (q_eqv_le _ _ heq) hhinge
  | chord1 =>
    rw [hk] at hkind
    constructor
    · exact hkind.1
    · have hc1 := env_chord1_sound (inst.cx i) (inst.cz i) (boxMarginL inst fac lo hi i) m (cert.lam i)
        hcx hkind.1 hkind.2.1 hkind.2.2.1 hkind.2.2.2 hmL
      have heq : Q.eqv (Q.sub (cert.lam i) (Q.mul (cert.lam i) m)) (Q.mul (cert.lam i) (Q.sub Q.one m)) := by
        have e1 := q_mul_sub_left (cert.lam i) Q.one m
        have e2 := q_eqv_sub _ _ _ _ (q_mul_one_right (cert.lam i)) (q_eqv_refl (Q.mul (cert.lam i) m))
        exact q_eqv_symm _ _ (q_eqv_trans _ _ _ e1 e2)
      exact q_le_trans _ _ _ (q_eqv_le _ _ heq) hc1
  | chord2 =>
    rw [hk] at hkind
    constructor
    · exact hkind.1
    · have hc2 := env_chord2_sound (inst.cx i) (inst.cz i) (boxMarginL inst fac lo hi i) (boxMarginU inst fac lo hi i) m (cert.lam i)
        hcx hkind.1 hkind.2.1 hkind.2.2.1 hkind.2.2.2 hmL hmU
      have heq :
          Q.eqv (Q.sub (Q.add (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i)))
                              (Q.mul (cert.lam i) (boxMarginU inst fac lo hi i)))
                       (Q.mul (cert.lam i) m))
                (Q.add (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i)))
                       (Q.mul (cert.lam i) (Q.sub (boxMarginU inst fac lo hi i) m))) := by
        have a1 := q_add_assoc
          (Q.mul (inst.cx i) (Q.sub Q.one (boxMarginU inst fac lo hi i)))
          (Q.mul (cert.lam i) (boxMarginU inst fac lo hi i))
          (Q.neg (Q.mul (cert.lam i) m))
        have a2 := q_eqv_symm _ _ (q_mul_sub_left (cert.lam i) (boxMarginU inst fac lo hi i) m)
        exact q_eqv_trans _ _ _ a1 (q_eqv_add _ _ _ _ (q_eqv_refl _) a2)
      exact q_le_trans _ _ _ (q_eqv_le _ _ heq) hc2

theorem v2_env_leaf_sound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (cert : V2EnvLeafCert) (sol : SVMSolution)
    (hfac : V2FactorValid inst fac T)
    (hcert : V2EnvLeafValid inst fac T lo hi cert)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T)
    (hin : InBox (fac.r + 1) lo hi (projCoord inst fac sol)) :
    Q.le T (svmObj inst sol) := by
  have hM0 : Q.le Q.zero inst.bigM :=
    q_le_trans Q.zero Q.two inst.bigM (by unfold Q.le Q.zero Q.two; decide) hfac.1
  have hrow_bd : ∀ i, i < inst.n →
      Q.le (Q.sub (envRowConst inst fac lo hi cert i)
                  (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
           (rowCost inst sol i) := by
    intro i hi_lt
    have hmb := box_margin_bounds inst fac T lo hi sol i hfac hfeas hobj hin hi_lt
    have hrv := hcert.1 i hi_lt
    have henv := v2_env_row_sound inst fac lo hi cert i (margin inst sol i)
      (hfac.2.2.1 i hi_lt) (hfac.2.2.2.1 i hi_lt) hrv hmb.1 hmb.2
    have hex := excess_hinge_sound (inst.cx i) (Q.sub Q.one inst.bigM) (margin inst sol i) (cert.eta i)
      (hfac.2.2.1 i hi_lt) hrv.1 hrv.2.1
    have hdom_m := feasible_margin_ge_domain inst sol i hfeas hi_lt hM0
    have hdom := domain_bound_sound (Q.sub (Q.ofInt (-1)) inst.bigM) (margin inst sol i) (cert.mu i)
      hrv.2.2.1 hdom_m
    have hramp := ramp_loss_decomp inst sol i hfeas hi_lt (hfac.2.2.1 i hi_lt) hfac.1
    have h1 := q_add_le_add _ _ _ _ henv.2 hex
    have h2 := q_add_le_add _ _ _ _ h1 hdom
    have h3 : Q.le (Q.add (Q.add (Q.sub (envRowIntercept inst fac lo hi cert i) (Q.mul (envRowSlope cert i) (margin inst sol i)))
                                 (Q.mul (cert.eta i) (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))))
                          (Q.mul (cert.mu i) (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) (margin inst sol i))))
                   (rowCost inst sol i) :=
      q_le_trans _ _ _ h2 (q_le_trans _ _ _ (q_eqv_le _ _ (q_add_zero_right _)) hramp)
    have hrho_nn : Q.le Q.zero (envRowRho cert i) :=
      q_add_nonneg _ _ (q_add_nonneg _ _ henv.1 hrv.1) hrv.2.2.1
    have hres := rank_residual_absorption inst sol fac.r fac.P fac.Qmat fac.eps fac.delta T i
      hfeas hfac.2.1 hfac.2.2.1 hfac.2.2.2.1 hfac.2.2.2.2.1 (hfac.2.2.2.2.2.1 i hi_lt) hfac.2.2.2.2.2.2 hobj
    have hshift :
        Q.le (Q.neg (Q.mul (envRowRho cert i) (Q.add (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta)))
             (Q.neg (Q.mul (envRowRho cert i) (margin inst sol i))) :=
      q_neg_le_neg _ _ (q_mul_le_mul_left (envRowRho cert i) _ _ hrho_nn hres.2)
    have hcomb_eq :
        Q.eqv (Q.sub (Q.add (Q.add (envRowIntercept inst fac lo hi cert i)
                                   (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM)))
                            (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))
                     (Q.mul (envRowRho cert i) (margin inst sol i)))
              (Q.add (Q.add (Q.sub (envRowIntercept inst fac lo hi cert i) (Q.mul (envRowSlope cert i) (margin inst sol i)))
                            (Q.mul (cert.eta i) (Q.sub (Q.sub Q.one inst.bigM) (margin inst sol i))))
                     (Q.mul (cert.mu i) (Q.sub (Q.sub (Q.ofInt (-1)) inst.bigM) (margin inst sol i)))) := by
      have d1 := q_mul_sub_left (cert.eta i) (Q.sub Q.one inst.bigM) (margin inst sol i)
      have d2 := q_mul_sub_left (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM) (margin inst sol i)
      have hrho_mul :
          Q.eqv (Q.mul (envRowRho cert i) (margin inst sol i))
                (Q.add (Q.add (Q.mul (envRowSlope cert i) (margin inst sol i))
                              (Q.mul (cert.eta i) (margin inst sol i)))
                       (Q.mul (cert.mu i) (margin inst sol i))) := by
        unfold envRowRho
        have m1 := q_mul_add_right (Q.add (envRowSlope cert i) (cert.eta i)) (cert.mu i) (margin inst sol i)
        have m2 := q_mul_add_right (envRowSlope cert i) (cert.eta i) (margin inst sol i)
        exact q_eqv_trans _ _ _ m1 (q_eqv_add _ _ _ _ m2 (q_eqv_refl _))
      have hsub_add3 : ∀ a b c x y z : Q,
          Q.eqv (Q.sub (Q.add (Q.add a b) c) (Q.add (Q.add x y) z))
                (Q.add (Q.add (Q.sub a x) (Q.sub b y)) (Q.sub c z)) := by
        intro a b c x y z
        have hneg2 : ∀ u v : Q, Q.eqv (Q.neg (Q.add u v)) (Q.add (Q.neg u) (Q.neg v)) := by
          intro u v; simp only [Q.eqv, Q.add, Q.neg]; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
        have h2p : ∀ p q r s : Q, Q.eqv (Q.add (Q.add p q) (Q.add r s)) (Q.add (Q.add p r) (Q.add q s)) := by
          intro p q r s
          have e1 := q_add_assoc p q (Q.add r s)
          have e2 := q_eqv_symm _ _ (q_add_assoc q r s)
          have e3 := q_eqv_add _ _ _ _ (q_add_comm q r) (q_eqv_refl s)
          have e4 := q_add_assoc r q s
          have e5 := q_eqv_symm _ _ (q_add_assoc p r (Q.add q s))
          exact q_eqv_trans _ _ _ e1 (q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl p) (q_eqv_trans _ _ _ e2 (q_eqv_trans _ _ _ e3 e4))) e5)
        unfold Q.sub
        have n1 := hneg2 (Q.add x y) z
        have n2 := q_eqv_add _ _ _ _ (hneg2 x y) (q_eqv_refl (Q.neg z))
        have s1 := q_eqv_add _ _ _ _ (q_eqv_refl (Q.add (Q.add a b) c)) (q_eqv_trans _ _ _ n1 n2)
        have s2 := h2p (Q.add a b) c (Q.add (Q.neg x) (Q.neg y)) (Q.neg z)
        have s3 := q_eqv_add _ _ _ _ (h2p a b (Q.neg x) (Q.neg y)) (q_eqv_refl (Q.add c (Q.neg z)))
        exact q_eqv_trans _ _ _ s1 (q_eqv_trans _ _ _ s2 s3)
      have eA := q_eqv_sub _ _ _ _ (q_eqv_refl (Q.add (Q.add (envRowIntercept inst fac lo hi cert i) (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM))) (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))) hrho_mul
      have eB := hsub_add3 (envRowIntercept inst fac lo hi cert i)
        (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM))
        (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM))
        (Q.mul (envRowSlope cert i) (margin inst sol i))
        (Q.mul (cert.eta i) (margin inst sol i))
        (Q.mul (cert.mu i) (margin inst sol i))
      have eC := q_eqv_add _ _ _ _ (q_eqv_add _ _ _ _ (q_eqv_refl (Q.sub (envRowIntercept inst fac lo hi cert i) (Q.mul (envRowSlope cert i) (margin inst sol i)))) (q_eqv_symm _ _ d1)) (q_eqv_symm _ _ d2)
      exact q_eqv_trans _ _ _ eA (q_eqv_trans _ _ _ eB eC)
    have h4 :
        Q.le (Q.sub (Q.add (Q.add (envRowIntercept inst fac lo hi cert i)
                                  (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM)))
                           (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))
                    (Q.mul (envRowRho cert i) (Q.add (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta)))
             (rowCost inst sol i) := by
      have hs := q_add_le_add _ _ _ _ (q_le_refl (Q.add (Q.add (envRowIntercept inst fac lo hi cert i) (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM))) (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))) hshift
      exact q_le_trans _ _ _ hs (q_le_trans _ _ _ (q_eqv_le _ _ hcomb_eq) h3)
    have h5 :
        Q.eqv (Q.sub (envRowConst inst fac lo hi cert i)
                     (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
              (Q.sub (Q.add (Q.add (envRowIntercept inst fac lo hi cert i)
                                   (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM)))
                            (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))
                     (Q.mul (envRowRho cert i) (Q.add (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta))) := by
      unfold envRowConst Q.sub
      have dm := q_mul_add_left (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i) fac.delta
      have hneg2 : Q.eqv (Q.neg (Q.add (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i))
                                       (Q.mul (envRowRho cert i) fac.delta)))
                         (Q.add (Q.neg (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
                                (Q.neg (Q.mul (envRowRho cert i) fac.delta))) := by
        simp only [Q.eqv, Q.add, Q.neg]; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      have a1 := q_add_assoc
        (Q.add (Q.add (envRowIntercept inst fac lo hi cert i) (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM)))
               (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM)))
        (Q.neg (Q.mul (envRowRho cert i) fac.delta))
        (Q.neg (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
      let baseTerm := Q.add (Q.add (envRowIntercept inst fac lo hi cert i) (Q.mul (cert.eta i) (Q.sub Q.one inst.bigM))) (Q.mul (cert.mu i) (Q.sub (Q.ofInt (-1)) inst.bigM))
      have a2 := q_eqv_add _ _ _ _ (q_eqv_refl baseTerm) (q_add_comm (Q.neg (Q.mul (envRowRho cert i) fac.delta)) (Q.neg (Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i))))
      have a3 := q_eqv_add _ _ _ _ (q_eqv_refl baseTerm) (q_eqv_symm _ _ hneg2)
      have a4 := q_eqv_add _ _ _ _ (q_eqv_refl baseTerm) (q_eqv_neg _ _ (q_eqv_symm _ _ dm))
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 (q_eqv_trans _ _ _ a3 a4))
    exact q_le_trans _ _ _ (q_eqv_le _ _ h5) h4
  have hsum_rows :
      Q.le (Q.sub (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))
                  (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i))))
           (Q.add (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)))
                  (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i))))) := by
    have h1 := sumQ_le inst.n _ _ hrow_bd
    have h2 := sumQ_sub inst.n (fun i => envRowConst inst fac lo hi cert i)
      (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i))
    have h3 := sumQ_add inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)) (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i)))
    exact q_le_trans _ _ _ (q_eqv_le _ _ (q_eqv_symm _ _ h2)) (q_le_trans _ _ _ h1 (q_eqv_le _ _ h3))
  have hgauge :
      Q.le (sumQ (fac.r + 1) (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))
           (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
    have hg0 := gauge_l1_sound inst sol fac.r fac.Qmat cert.g hfeas hcert.2.2.2.1
    have hs_nn : Q.le Q.zero (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
      apply sumQ_nonneg; intro j hj
      have hcs0 : Q.le Q.zero (inst.cs j) :=
        q_le_trans Q.zero Q.one (inst.cs j) (by unfold Q.le Q.zero Q.one; decide) (hfac.2.1 j hj)
      exact q_mul_nonneg _ _ hcs0 (hfeas.1 j hj)
    have hg1 := q_mul_le_mul_left cert.gamma _ _ hcert.2.1 hg0
    have hg2 : Q.le (Q.mul cert.gamma (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))))
                    (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) := by
      have hc := q_mul_le_mul_left (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) cert.gamma Q.one hs_nn hcert.2.2.1
      have c1 : Q.eqv (Q.mul cert.gamma (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))))
                      (Q.mul (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j))) cert.gamma) := by
        simp only [Q.eqv, Q.mul]; ac_rfl
      exact q_le_trans _ _ _ (q_eqv_le _ _ c1) (q_le_trans _ _ _ hc (q_eqv_le _ _ (q_mul_one_right _)))
    have hg_eq :
        Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))
              (Q.mul cert.gamma (sumQ fac.r (fun k => Q.mul (cert.g k) (projW inst.n fac.Qmat sol.u k)))) := by
      change Q.eqv (Q.add (sumQ fac.r (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))
                          (Q.mul (if fac.r < fac.r then Q.mul cert.gamma (cert.g fac.r) else Q.zero) (projCoord inst fac sol fac.r)))
                   (Q.mul cert.gamma (sumQ fac.r (fun k => Q.mul (cert.g k) (projW inst.n fac.Qmat sol.u k))))
      have hlast : Q.eqv (Q.mul (if fac.r < fac.r then Q.mul cert.gamma (cert.g fac.r) else Q.zero) (projCoord inst fac sol fac.r)) Q.zero := by
        simp; exact q_mul_zero_left _
      have hpre :
          Q.eqv (sumQ fac.r (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))
                (sumQ fac.r (fun k => Q.mul cert.gamma (Q.mul (cert.g k) (projW inst.n fac.Qmat sol.u k)))) := by
        apply sumQ_eqv; intro k hk
        unfold projCoord; simp [hk]
        exact q_mul_assoc cert.gamma (cert.g k) (projW inst.n fac.Qmat sol.u k)
      have hmul := sumQ_mul_left fac.r cert.gamma (fun k => Q.mul (cert.g k) (projW inst.n fac.Qmat sol.u k))
      exact q_eqv_trans _ _ _ (q_eqv_add _ _ _ _ hpre hlast) (q_eqv_trans _ _ _ (q_add_zero_right _) hmul)
    exact q_le_trans _ _ _ (q_eqv_le _ _ hg_eq) (q_le_trans _ _ _ hg1 hg2)
  have hrho_swap :
      Q.eqv (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
            (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k)))
                                              (projCoord inst fac sol k))) := by
    have h1 : Q.eqv (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
                    (sumQ inst.n (fun i => sumQ (fac.r + 1) (fun k => Q.mul (Q.mul (envRowRho cert i) (projCoeff inst fac i k)) (projCoord inst fac sol k)))) := by
      apply sumQ_eqv; intro i _
      have a1 := q_eqv_mul_left (envRowRho cert i) _ _ (projMargin_eqv_sum inst fac sol i)
      have a2 := q_eqv_symm _ _ (sumQ_mul_left (fac.r + 1) (envRowRho cert i) (fun k => Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k)))
      have a3 : Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (envRowRho cert i) (Q.mul (projCoeff inst fac i k) (projCoord inst fac sol k))))
                      (sumQ (fac.r + 1) (fun k => Q.mul (Q.mul (envRowRho cert i) (projCoeff inst fac i k)) (projCoord inst fac sol k))) := by
        apply sumQ_eqv; intro k _
        exact q_eqv_symm _ _ (q_mul_assoc _ _ _)
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 a3)
    have h2 := sumQ_swap inst.n (fac.r + 1) (fun i k => Q.mul (Q.mul (envRowRho cert i) (projCoeff inst fac i k)) (projCoord inst fac sol k))
    have h3 : Q.eqv (sumQ (fac.r + 1) (fun k => sumQ inst.n (fun i => Q.mul (Q.mul (envRowRho cert i) (projCoeff inst fac i k)) (projCoord inst fac sol k))))
                    (sumQ (fac.r + 1) (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))) (projCoord inst fac sol k))) := by
      apply sumQ_eqv; intro k _
      exact sumQ_mul_right inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k)) (projCoord inst fac sol k)
    exact q_eqv_trans _ _ _ h1 (q_eqv_trans _ _ _ h2 h3)
  have hq_eq :
      Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (envAggQ inst fac cert k) (projCoord inst fac sol k)))
            (Q.sub (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
                   (sumQ (fac.r + 1) (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))) := by
    have hp : Q.eqv (sumQ (fac.r + 1) (fun k => Q.mul (envAggQ inst fac cert k) (projCoord inst fac sol k)))
                    (sumQ (fac.r + 1) (fun k => Q.sub
                      (Q.mul (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))) (projCoord inst fac sol k))
                      (Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))) := by
      apply sumQ_eqv; intro k _
      unfold envAggQ
      have c1 : Q.eqv (Q.mul (Q.sub (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k)))
                                    (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero))
                             (projCoord inst fac sol k))
                      (Q.mul (projCoord inst fac sol k)
                             (Q.sub (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k)))
                                    (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero))) := by
        simp only [Q.eqv, Q.mul]; ac_rfl
      have c2 := q_mul_sub_left (projCoord inst fac sol k) (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))) (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero)
      have c3 : Q.eqv (Q.mul (projCoord inst fac sol k) (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))))
                      (Q.mul (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))) (projCoord inst fac sol k)) := by
        simp only [Q.eqv, Q.mul]; ac_rfl
      have c4 : Q.eqv (Q.mul (projCoord inst fac sol k) (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero))
                      (Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)) := by
        simp only [Q.eqv, Q.mul]; ac_rfl
      exact q_eqv_trans _ _ _ c1 (q_eqv_trans _ _ _ c2 (q_eqv_sub _ _ _ _ c3 c4))
    have hs := sumQ_sub (fac.r + 1)
      (fun k => Q.mul (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projCoeff inst fac i k))) (projCoord inst fac sol k))
      (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k))
    exact q_eqv_trans _ _ _ hp (q_eqv_trans _ _ _ hs (q_eqv_sub _ _ _ _ (q_eqv_symm _ _ hrho_swap) (q_eqv_refl _)))
  have htot := q_add_le_add _ _ _ _ hgauge hsum_rows
  have hL_alg :
      Q.eqv (Q.sub (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))
                   (sumQ (fac.r + 1) (fun k => Q.mul (envAggQ inst fac cert k) (projCoord inst fac sol k))))
            (Q.add (sumQ (fac.r + 1) (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k)))
                   (Q.sub (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))
                          (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i))))) := by
    have e1 := q_eqv_sub _ _ _ _ (q_eqv_refl (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))) hq_eq
    have hneg_sub : ∀ a b : Q, Q.eqv (Q.neg (Q.sub a b)) (Q.add b (Q.neg a)) := by
      intro a b
      exact q_eqv_trans _ _ _ (q_neg_sub_flip a b) (q_eqv_refl _)
    have e2 := q_eqv_add _ _ _ _ (q_eqv_refl (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i)))
      (hneg_sub (sumQ inst.n (fun i => Q.mul (envRowRho cert i) (projMargin inst fac.r fac.P fac.Qmat sol i)))
                (sumQ (fac.r + 1) (fun k => Q.mul (if k < fac.r then Q.mul cert.gamma (cert.g k) else Q.zero) (projCoord inst fac sol k))))
    have e3 : ∀ c g r : Q, Q.eqv (Q.add c (Q.add g (Q.neg r))) (Q.add g (Q.sub c r)) := by
      intro c g r
      unfold Q.sub
      have a1 := q_eqv_symm _ _ (q_add_assoc c g (Q.neg r))
      have a2 := q_eqv_add _ _ _ _ (q_add_comm c g) (q_eqv_refl (Q.neg r))
      have a3 := q_add_assoc g c (Q.neg r)
      exact q_eqv_trans _ _ _ a1 (q_eqv_trans _ _ _ a2 a3)
    exact q_eqv_trans _ _ _ e1 (q_eqv_trans _ _ _ e2 (e3 _ _ _))
  have hR_assoc :
      Q.eqv (Q.add (sumQ inst.n (fun j => Q.mul (inst.cs j) (sol.s j)))
                   (Q.add (sumQ inst.n (fun i => Q.mul (inst.cx i) (sol.xi i)))
                          (sumQ inst.n (fun i => Q.mul (inst.cz i) (Q.ofInt (sol.z i))))))
            (svmObj inst sol) :=
    q_eqv_symm _ _ (q_add_assoc _ _ _)
  have hbox_q := (box_lin_bounds (fac.r + 1) (envAggQ inst fac cert) lo hi (projCoord inst fac sol) hin).2
  have hbound_le :
      Q.le (envLeafBound inst fac lo hi cert)
           (Q.sub (sumQ inst.n (fun i => envRowConst inst fac lo hi cert i))
                  (sumQ (fac.r + 1) (fun k => Q.mul (envAggQ inst fac cert k) (projCoord inst fac sol k)))) :=
    q_sub_le_sub _ _ _ _ (q_le_refl _) hbox_q
  exact q_le_trans _ _ _ hcert.2.2.2.2
    (q_le_trans _ _ _ hbound_le
      (q_le_trans _ _ _ (q_eqv_le _ _ hL_alg)
        (q_le_trans _ _ _ htot (q_eqv_le _ _ hR_assoc))))

structure V2IncLeafCert where
  z1 : Nat → Bool
  alpha : Nat → Q

def V2IncLeafValid (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (cert : V2IncLeafCert) : Prop :=
  (∀ i, i < inst.n → Q.le Q.zero (cert.alpha i)) ∧
  (∀ i, i < inst.n → Q.le (cert.alpha i) (inst.cx i)) ∧
  (∀ j, j < inst.n → Q.le (Q.abs (sumQ inst.n (fun i => Q.mul (cert.alpha i) (inst.A i j)))) (inst.cs j)) ∧
  Q.eqv (sumQ inst.n (fun i => Q.mul (cert.alpha i) (inst.y i))) Q.zero ∧
  (∀ i, i < inst.n → cert.z1 i = true → Q.lt (boxMarginU inst fac lo hi i) (Q.ofInt (-1))) ∧
  (∀ i, i < inst.n → cert.z1 i = false →
    Q.le (Q.mul (cert.alpha i) (Q.sub Q.one (Q.sub (boxProjL inst fac lo hi i) fac.delta))) (inst.cz i)) ∧
  Q.le T (sumQ inst.n (incDualRowVal inst cert.z1 cert.alpha))

theorem v2_inc_leaf_sound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (cert : V2IncLeafCert) (sol : SVMSolution)
    (hfac : V2FactorValid inst fac T)
    (hcert : V2IncLeafValid inst fac T lo hi cert)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T)
    (hin : InBox (fac.r + 1) lo hi (projCoord inst fac sol)) :
    Q.le T (svmObj inst sol) := by
  have hz1_forced : ∀ i, i < inst.n → cert.z1 i = true → Q.lt (margin inst sol i) (Q.ofInt (-1)) := by
    intro i hi_lt hz
    have hmb := box_margin_bounds inst fac T lo hi sol i hfac hfeas hobj hin hi_lt
    exact q_lt_of_le_of_lt _ _ _ hmb.2 (hcert.2.2.2.2.1 i hi_lt hz)
  have hz0_safe : ∀ i, i < inst.n → cert.z1 i = false →
      Q.le (Q.mul (cert.alpha i) (Q.sub Q.one (margin inst sol i))) (inst.cz i) := by
    intro i hi_lt hz
    have hmb := box_margin_bounds inst fac T lo hi sol i hfac hfeas hobj hin hi_lt
    have hL_raw : Q.le (Q.sub (boxProjL inst fac lo hi i) fac.delta) (margin inst sol i) :=
      q_le_trans _ _ _ (q_max_ge_right _ _) hmb.1
    have h1m : Q.le (Q.sub Q.one (margin inst sol i)) (Q.sub Q.one (Q.sub (boxProjL inst fac lo hi i) fac.delta)) :=
      q_sub_le_sub Q.one Q.one (margin inst sol i) _ (q_le_refl Q.one) hL_raw
    exact q_le_trans _ _ _ (q_mul_le_mul_left (cert.alpha i) _ _ (hcert.1 i hi_lt) h1m) (hcert.2.2.2.2.2.1 i hi_lt hz)
  have hinc := incumbent_cell_closure_sound inst sol cert.z1 cert.alpha
    hfeas hfac.2.2.1 hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.1 hz1_forced hz0_safe
  exact q_le_trans _ _ _ hcert.2.2.2.2.2.2 hinc

structure V2InfeasLeafCert where
  row : Nat

def V2InfeasLeafValid (inst : SVMInstance) (fac : V2Factor)
    (lo hi : Nat → Q) (cert : V2InfeasLeafCert) : Prop :=
  cert.row < inst.n ∧
  Q.lt (boxMarginU inst fac lo hi cert.row) (Q.sub (Q.ofInt (-1)) inst.bigM)

theorem v2_infeas_leaf_sound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (cert : V2InfeasLeafCert) (sol : SVMSolution)
    (hfac : V2FactorValid inst fac T)
    (hcert : V2InfeasLeafValid inst fac lo hi cert)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T)
    (hin : InBox (fac.r + 1) lo hi (projCoord inst fac sol)) :
    Q.le T (svmObj inst sol) := by
  have hM0 : Q.le Q.zero inst.bigM :=
    q_le_trans Q.zero Q.two inst.bigM (by unfold Q.le Q.zero Q.two; decide) hfac.1
  have hdom := feasible_margin_ge_domain inst sol cert.row hfeas hcert.1 hM0
  have hmb := box_margin_bounds inst fac T lo hi sol cert.row hfac hfeas hobj hin hcert.1
  exact absurd (q_le_trans _ _ _ hdom hmb.2) (q_not_le_of_lt _ _ hcert.2)

inductive V2LeafCert where
  | env (c : V2EnvLeafCert) : V2LeafCert
  | inc (c : V2IncLeafCert) : V2LeafCert
  | infeas (c : V2InfeasLeafCert) : V2LeafCert

def V2LeafCertValid (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) : V2LeafCert → Prop
  | V2LeafCert.env c    => V2EnvLeafValid inst fac T lo hi c
  | V2LeafCert.inc c    => V2IncLeafValid inst fac T lo hi c
  | V2LeafCert.infeas c => V2InfeasLeafValid inst fac lo hi c

theorem v2_leaf_cert_sound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (lc : V2LeafCert) (sol : SVMSolution)
    (hfac : V2FactorValid inst fac T)
    (hlc : V2LeafCertValid inst fac T lo hi lc)
    (hfeas : Feasible inst sol)
    (hobj : Q.le (svmObj inst sol) T)
    (hin : InBox (fac.r + 1) lo hi (projCoord inst fac sol)) :
    Q.le T (svmObj inst sol) := by
  cases lc with
  | env c    => exact v2_env_leaf_sound inst fac T lo hi c sol hfac hlc hfeas hobj hin
  | inc c    => exact v2_inc_leaf_sound inst fac T lo hi c sol hfac hlc hfeas hobj hin
  | infeas c => exact v2_infeas_leaf_sound inst fac T lo hi c sol hfac hlc hfeas hobj hin

inductive V2BoxCertTree where
  | leaf (lc : V2LeafCert) : V2BoxCertTree
  | split (coord : Nat) (thresh : Q) (left right : V2BoxCertTree) : V2BoxCertTree

def v2CertToBoxTree : V2BoxCertTree → BoxTree
  | V2BoxCertTree.leaf _ => BoxTree.leaf
  | V2BoxCertTree.split coord thresh left right =>
      BoxTree.split coord thresh (v2CertToBoxTree left) (v2CertToBoxTree right)

def V2BoxCertTreeValid (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) : V2BoxCertTree → Prop
  | V2BoxCertTree.leaf lc => V2LeafCertValid inst fac T lo hi lc
  | V2BoxCertTree.split coord thresh left right =>
      coord < fac.r + 1 ∧
      V2BoxCertTreeValid inst fac T lo (setCoord hi coord thresh) left ∧
      V2BoxCertTreeValid inst fac T (setCoord lo coord thresh) hi right

theorem v2_box_cert_tree_to_valid (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (lo hi : Nat → Q) (ct : V2BoxCertTree)
    (hfac : V2FactorValid inst fac T)
    (hct : V2BoxCertTreeValid inst fac T lo hi ct) :
    BoxTreeValid inst (fac.r + 1) (projCoord inst fac) T lo hi (v2CertToBoxTree ct) := by
  induction ct generalizing lo hi with
  | leaf lc =>
    intro sol hfeas hobj hin
    exact v2_leaf_cert_sound inst fac T lo hi lc sol hfac hct hfeas hobj hin
  | split coord thresh left right ihl ihr =>
    exact ⟨hct.1,
           ihl lo (setCoord hi coord thresh) hct.2.1,
           ihr (setCoord lo coord thresh) hi hct.2.2⟩

theorem v2_box_cert_tree_global_bound (inst : SVMInstance) (fac : V2Factor) (T : Q)
    (rc : V2RootBoxCert) (ct : V2BoxCertTree)
    (hfac : V2FactorValid inst fac T)
    (hrc : V2RootBoxValid inst fac rc)
    (hct : V2BoxCertTreeValid inst fac T rc.rootLo rc.rootHi ct) :
    ∀ sol, Feasible inst sol → Q.le T (svmObj inst sol) :=
  box_tree_global_bound inst (fac.r + 1) (projCoord inst fac) T rc.rootLo rc.rootHi (v2CertToBoxTree ct)
    (fun sol hfeas hobj => v2_root_box_sound inst fac T rc sol hfac hrc hfeas hobj)
    (v2_box_cert_tree_to_valid inst fac T rc.rootLo rc.rootHi ct hfac hct)

/-! #### 6.6 Concrete Verified v2 Box-Partition Optimality Witness (Rules E, I, X) & Unabsorbed-Residual Refutation -/

def v2ToyFac : V2Factor :=
  V2Factor.mk 0 (fun _ _ => Q.zero) (fun _ _ => Q.zero) Q.zero Q.zero

def v2ToyRootBox : V2RootBoxCert :=
  V2RootBoxCert.mk
    (fun _ => Q.ofInt (-102))
    (fun _ => Q.ofInt 102)
    (fun _ i => if i = 0 then Q.one else Q.zero)
    (fun _ i => if i = 1 then Q.one else Q.zero)

def v2ToyLeafInfeas : V2LeafCert :=
  V2LeafCert.infeas (V2InfeasLeafCert.mk 0)

def v2ToyLeafEnvFull0 : V2LeafCert :=
  V2LeafCert.env (V2EnvLeafCert.mk
    (fun i => if i = 0 then V2EnvKind.full else V2EnvKind.zero)
    (fun _ => Q.zero) (fun _ => Q.zero) (fun _ => Q.zero)
    Q.zero (fun _ => Q.zero))

def v2ToyLeafEnvHinge : V2LeafCert :=
  V2LeafCert.env (V2EnvLeafCert.mk
    (fun _ => V2EnvKind.hinge)
    (fun _ => Q.one) (fun _ => Q.zero) (fun _ => Q.zero)
    Q.zero (fun _ => Q.zero))

def v2ToyLeafInc : V2LeafCert :=
  V2LeafCert.inc (V2IncLeafCert.mk (fun _ => false) (fun _ => Q.one))

def v2ToyLeafEnvFull1 : V2LeafCert :=
  V2LeafCert.env (V2EnvLeafCert.mk
    (fun i => if i = 1 then V2EnvKind.full else V2EnvKind.zero)
    (fun _ => Q.zero) (fun _ => Q.zero) (fun _ => Q.zero)
    Q.zero (fun _ => Q.zero))

def v2ToyCertTree : V2BoxCertTree :=
  V2BoxCertTree.split 0 (Q.mk (-203) 2 (by omega))
    (V2BoxCertTree.leaf v2ToyLeafInfeas)
    (V2BoxCertTree.split 0 (Q.ofInt (-1))
      (V2BoxCertTree.leaf v2ToyLeafEnvFull0)
      (V2BoxCertTree.split 0 Q.zero
        (V2BoxCertTree.leaf v2ToyLeafEnvHinge)
        (V2BoxCertTree.split 0 Q.one
          (V2BoxCertTree.leaf v2ToyLeafInc)
          (V2BoxCertTree.leaf v2ToyLeafEnvFull1))))

theorem v2_toy_fac_valid : V2FactorValid toyInst v2ToyFac Q.two := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [toyInst, Q.le, Q.two, Q.ofInt]; decide
  · intro j _; dsimp [toyInst, Q.le, Q.one]; decide
  · intro i _; dsimp [toyInst, Q.le, Q.zero, Q.one]; decide
  · intro i _; dsimp [toyInst, Q.le, Q.zero, Q.two]; decide
  · dsimp [v2ToyFac, Q.le, Q.zero]; decide
  · intro i _ j _; dsimp [toyInst, v2ToyFac, sumQ, Q.le, Q.abs, Q.sub, Q.add, Q.neg, Q.zero]; decide
  · dsimp [v2ToyFac, Q.le, Q.mul, Q.zero, Q.two]; decide

theorem v2_toy_root_valid : V2RootBoxValid toyInst v2ToyFac v2ToyRootBox := by
  intro c hc
  dsimp [v2ToyFac] at hc
  have hc0 : c = 0 := by omega
  subst hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => dsimp [v2ToyRootBox, Q.le, Q.zero, Q.one]; decide
    | 1 => dsimp [v2ToyRootBox, Q.le, Q.zero, Q.one]; decide
    | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  · intro k hk
    dsimp [v2ToyFac] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp [toyInst, v2ToyFac, v2ToyRootBox, projCoeff, sumQ, Q.eqv, Q.add, Q.mul, Q.zero, Q.one, Q.neg]
  · dsimp [toyInst, v2ToyFac, v2ToyRootBox, sumQ, Q.le, Q.sub, Q.add, Q.neg, Q.mul, Q.zero, Q.one, Q.ofInt]; decide
  · intro i hi
    match i with
    | 0 => dsimp [v2ToyRootBox, Q.le, Q.zero, Q.one]; decide
    | 1 => dsimp [v2ToyRootBox, Q.le, Q.zero, Q.one]; decide
    | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  · intro k hk
    dsimp [v2ToyFac] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp [toyInst, v2ToyFac, v2ToyRootBox, projCoeff, sumQ, Q.eqv, Q.add, Q.mul, Q.zero, Q.one, Q.neg]
  · dsimp [toyInst, v2ToyFac, v2ToyRootBox, sumQ, Q.le, Q.sub, Q.add, Q.neg, Q.mul, Q.zero, Q.one, Q.ofInt]; decide

theorem v2_toy_cert_tree_valid :
    V2BoxCertTreeValid toyInst v2ToyFac Q.two v2ToyRootBox.rootLo v2ToyRootBox.rootHi v2ToyCertTree := by
  refine ⟨by dsimp [v2ToyFac]; omega, ?_, ⟨by dsimp [v2ToyFac]; omega, ?_, ⟨by dsimp [v2ToyFac]; omega, ?_, ⟨by dsimp [v2ToyFac]; omega, ?_, ?_⟩⟩⟩⟩
  · refine ⟨by dsimp [toyInst]; omega, ?_⟩
    dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxMarginU, boxProjU, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.lt, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.ofInt]
    decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide, ?_⟩
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxMarginU, boxProjU, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | 1 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide, trivial⟩
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · dsimp [Q.le, Q.zero]; decide
    · dsimp [Q.le, Q.zero, Q.one]; decide
    · intro j _; dsimp [toyInst, v2ToyFac, sumQ, Q.le, Q.abs, Q.zero, Q.one]; decide
    · dsimp [toyInst, v2ToyFac, v2ToyRootBox, envLeafBound, envRowConst, envRowIntercept, envRowRho, envRowSlope, envAggQ, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
      decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide,
                by dsimp [Q.le, Q.zero, Q.one]; decide,
                by dsimp [toyInst, Q.le, Q.one]; decide, ?_⟩
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxMarginL, boxProjL, boxLinMin, boxTermMin, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.min, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | 1 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide,
                by dsimp [Q.le, Q.zero, Q.one]; decide,
                by dsimp [toyInst, Q.le, Q.one]; decide, ?_⟩
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxMarginL, boxProjL, boxLinMin, boxTermMin, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.min, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · dsimp [Q.le, Q.zero]; decide
    · dsimp [Q.le, Q.zero, Q.one]; decide
    · intro j _; dsimp [toyInst, v2ToyFac, sumQ, Q.le, Q.abs, Q.zero, Q.one]; decide
    · dsimp [toyInst, v2ToyFac, v2ToyRootBox, envLeafBound, envRowConst, envRowIntercept, envRowRho, envRowSlope, envAggQ, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
      decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; dsimp [Q.le, Q.zero, Q.one]; decide
    · intro i _; dsimp [toyInst, Q.le, Q.one]; decide
    · intro j _; dsimp [toyInst, sumQ, Q.le, Q.abs, Q.add, Q.mul, Q.zero, Q.one]; decide
    · dsimp [toyInst, sumQ, Q.eqv, Q.add, Q.mul, Q.neg, Q.zero, Q.one]
    · intro i _ hz; cases hz
    · intro i hi _
      match i with
      | 0 =>
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxProjL, boxLinMin, boxTermMin, projCoeff, setCoord, sumQ, Q.le, Q.min, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | 1 =>
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxProjL, boxLinMin, boxTermMin, projCoeff, setCoord, sumQ, Q.le, Q.min, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · dsimp [toyInst, incDualRowVal, sumQ, Q.le, Q.add, Q.zero, Q.one, Q.two]; decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide, trivial⟩
      | 1 =>
        refine ⟨by dsimp [Q.le, Q.zero]; decide,
                by dsimp [toyInst, Q.le, Q.zero, Q.one]; decide,
                by dsimp [Q.le, Q.zero]; decide, ?_⟩
        dsimp [toyInst, v2ToyFac, v2ToyRootBox, boxMarginU, boxProjU, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
        decide
      | k + 2 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · dsimp [Q.le, Q.zero]; decide
    · dsimp [Q.le, Q.zero, Q.one]; decide
    · intro j _; dsimp [toyInst, v2ToyFac, sumQ, Q.le, Q.abs, Q.zero, Q.one]; decide
    · dsimp [toyInst, v2ToyFac, v2ToyRootBox, envLeafBound, envRowConst, envRowIntercept, envRowRho, envRowSlope, envAggQ, boxLinMax, boxTermMax, projCoeff, setCoord, sumQ, Q.le, Q.max, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]
      decide

theorem box_toy_optimal :
    Feasible toyInst toySol ∧ (∀ sol, Feasible toyInst sol → Q.le (svmObj toyInst toySol) (svmObj toyInst sol)) := by
  have hdual : ∀ sol, Feasible toyInst sol → Q.le Q.two (svmObj toyInst sol) :=
    v2_box_cert_tree_global_bound toyInst v2ToyFac Q.two v2ToyRootBox v2ToyCertTree
      v2_toy_fac_valid v2_toy_root_valid v2_toy_cert_tree_valid
  have htight : Q.eqv (svmObj toyInst toySol) Q.two := by
    unfold svmObj toyInst toySol sumQ; simp only [Q.eqv, Q.add, Q.mul, Q.zero, Q.one, Q.two, Q.ofInt]; decide
  exact exact_primal_dual_optimality toyInst toySol Q.two hdual toy_feasible htight

theorem unabsorbed_rank_residual_unsound :
    ∃ (m mtilde eps delta : Q),
      Q.le Q.zero eps ∧
      Q.le (Q.abs (Q.sub m mtilde)) eps ∧
      Q.lt delta eps ∧
      ¬ Q.le (Q.sub mtilde delta) m := by
  refine ⟨Q.zero, Q.one, Q.one, Q.zero, ?_, ?_, ?_, ?_⟩
  · simp only [Q.le, Q.zero, Q.one]; decide
  · simp only [Q.le, Q.abs, Q.sub, Q.add, Q.neg, Q.zero, Q.one]; decide
  · simp only [Q.lt, Q.zero, Q.one]; decide
  · simp only [Q.le, Q.sub, Q.add, Q.neg, Q.zero, Q.one]; decide

end Gsvm2rl
