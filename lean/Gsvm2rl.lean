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

end Gsvm2rl
