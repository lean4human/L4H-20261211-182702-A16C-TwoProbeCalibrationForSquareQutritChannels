import Target

open scoped BigOperators


def QC.dot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def QC.cross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma QC.polar_id (e f u v : Fin 3 → ℝ) :
    QC.dot (QC.cross e f) (QC.cross e f) * QC.dot u v =
      QC.dot (QC.cross e f) u * QC.dot (QC.cross e f) v
      + QC.dot f f * QC.dot e u * QC.dot e v + QC.dot e e * QC.dot f u * QC.dot f v
      - QC.dot e f * (QC.dot e u * QC.dot f v + QC.dot f u * QC.dot e v) := by
  simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma QC.coplanar_aux (qa ya qb yb : Fin 3 → ℝ)
    (hA1 : 2 * QC.dot qa qa = QC.dot ya ya) (hA2 : QC.dot qa ya = 0)
    (hB1 : 2 * QC.dot qb qb = QC.dot yb yb) (hB2 : QC.dot qb yb = 0)
    (hAB1 : 2 * QC.dot qa qb = QC.dot ya yb) (hAB2 : QC.dot qa yb + QC.dot ya qb = 0) :
    QC.dot (QC.cross qa ya) qb * QC.dot (QC.cross qa ya) yb = 0 ∧
    QC.dot (QC.cross qa ya) yb ^ 2 = 2 * QC.dot (QC.cross qa ya) qb ^ 2 := by
  have I1 := QC.polar_id qa ya qb yb
  have I2 := QC.polar_id qa ya yb yb
  have I3 := QC.polar_id qa ya qb qb
  have dsym : ∀ x y : Fin 3 → ℝ, QC.dot x y = QC.dot y x := by
    intro x y; simp only [QC.dot]; ring
  rw [dsym ya qb] at I1 I3
  rw [dsym ya yb, dsym qa yb] at I1 I2
  rw [dsym qa qb] at I1 I3
  set g := QC.cross qa ya
  set A := QC.dot qa qa
  set Ya := QC.dot ya ya
  set c := QC.dot qb qa
  set k1 := QC.dot yb qa
  set k2 := QC.dot qb ya
  set d := QC.dot yb ya
  set h := QC.dot qa ya
  rw [dsym qa qb] at hAB1
  rw [dsym ya yb] at hAB1
  rw [dsym qa yb, dsym ya qb] at hAB2
  constructor
  · linear_combination (-1 : ℝ) * I1 + QC.dot g g * hB2 + (A * k2) * hAB1 + (c * k1) * hA1
      - (2 * A * c) * hAB2 + (d * c + k1 * k2) * hA2
  · linear_combination (-1 : ℝ) * I2 + 2 * I3 - QC.dot g g * hB1 + (A * (d + 2 * c)) * hAB1
      + (k1 ^ 2 - 2 * c ^ 2) * hA1 - (2 * A * (k1 - k2)) * hAB2 + (2 * d * k1 - 4 * c * k2) * hA2

lemma QC.dot_comm (x y : Fin 3 → ℝ) : QC.dot x y = QC.dot y x := by
  simp only [QC.dot]; ring

lemma QC.dot_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ QC.dot v v := by
  simp only [QC.dot]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma QC.eq_zero_of_dot_self {v : Fin 3 → ℝ} (h : QC.dot v v = 0) : v = 0 := by
  simp only [QC.dot] at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma QC.dot_self_ne_zero {v : Fin 3 → ℝ} (h : v ≠ 0) : QC.dot v v ≠ 0 :=
  fun h' => h (QC.eq_zero_of_dot_self h')

lemma QC.coplanar (qa ya qb yb : Fin 3 → ℝ)
    (hA1 : 2 * QC.dot qa qa = QC.dot ya ya) (hA2 : QC.dot qa ya = 0)
    (hB1 : 2 * QC.dot qb qb = QC.dot yb yb) (hB2 : QC.dot qb yb = 0)
    (hAB1 : 2 * QC.dot qa qb = QC.dot ya yb) (hAB2 : QC.dot qa yb + QC.dot ya qb = 0) :
    QC.dot (QC.cross qa ya) qb = 0 := by
  obtain ⟨e1, e2⟩ := QC.coplanar_aux qa ya qb yb hA1 hA2 hB1 hB2 hAB1 hAB2
  set X := QC.dot (QC.cross qa ya) qb
  set W := QC.dot (QC.cross qa ya) yb
  have h4 : 2 * X ^ 4 = 0 := by
    have : X ^ 2 * W ^ 2 = 0 := by rw [← mul_pow, e1]; ring
    rw [e2] at this; linear_combination this
  have : X ^ 4 = 0 := by linarith
  exact pow_eq_zero_iff (by norm_num) |>.mp this

lemma QC.line (q n v : Fin 3 → ℝ) (hq : QC.dot v q = 0) (hn : QC.dot v n = 0) (i : Fin 3) :
    QC.dot (QC.cross q n) (QC.cross q n) * v i = QC.dot (QC.cross q n) v * QC.cross q n i := by
  fin_cases i <;>
  · simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hq hn ⊢
    first
    | linear_combination ((q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * n 0
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * q 0) * hn
        + ((n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * q 0
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * n 0) * hq
    | linear_combination ((q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * n 1
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * q 1) * hn
        + ((n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * q 1
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * n 1) * hq
    | linear_combination ((q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * n 2
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * q 2) * hn
        + ((n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * q 2
        - (q 0 * n 0 + q 1 * n 1 + q 2 * n 2) * n 2) * hq

lemma QC.zero_of_perp (q n v : Fin 3 → ℝ) (hq : QC.dot v q = 0) (hn : QC.dot v n = 0)
    (hm : QC.dot (QC.cross q n) (QC.cross q n) ≠ 0) (hv : QC.dot (QC.cross q n) v = 0) :
    v = 0 := by
  funext i
  have := QC.line q n v hq hn i
  rw [hv, zero_mul] at this
  simpa [hm] using this

lemma QC.perp_line (q n v w : Fin 3 → ℝ) (h1 : QC.dot v q = 0) (h2 : QC.dot v n = 0)
    (h3 : QC.dot w q = 0) (h4 : QC.dot w n = 0) (h5 : QC.dot v w = 0)
    (hm : QC.dot (QC.cross q n) (QC.cross q n) ≠ 0) : v = 0 ∨ w = 0 := by
  have Hv := QC.line q n v h1 h2
  have Hw := QC.line q n w h3 h4
  have key : QC.dot (QC.cross q n) v * QC.dot (QC.cross q n) w
      * QC.dot (QC.cross q n) (QC.cross q n) = 0 := by
    have hv0 := Hv 0; have hv1 := Hv 1; have hv2 := Hv 2
    have hw0 := Hw 0; have hw1 := Hw 1; have hw2 := Hw 2
    clear Hv Hw hm
    generalize QC.cross q n = m at *
    generalize hb : QC.dot m v = b at *
    generalize hc : QC.dot m w = c at *
    simp only [QC.dot] at hv0 hv1 hv2 hw0 hw1 hw2 h5 ⊢
    linear_combination (-c * m 0) * hv0 + (-c * m 1) * hv1 + (-c * m 2) * hv2
      - ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * v 0) * hw0
      - ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * v 1) * hw1
      - ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * v 2) * hw2
      + (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) ^ 2 * h5
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (QC.zero_of_perp q n v h1 h2 hm h)
    · exact Or.inr (QC.zero_of_perp q n w h3 h4 hm h)
  · exact absurd h hm

def QC.col (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Fin 3 → ℝ := fun i => A i j

def QC.Rel (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  2 * QC.dot (QC.col A 1) (QC.col B 1) = QC.dot (QC.col A 0) (QC.col B 0)
      + QC.dot (QC.col A 2) (QC.col B 2) ∧
  QC.dot (QC.col A 0) (QC.col B 2) + QC.dot (QC.col A 2) (QC.col B 0) = 0 ∧
  QC.dot (QC.col A 1) (QC.col B 0) + QC.dot (QC.col A 0) (QC.col B 1) = 0 ∧
  QC.dot (QC.col A 1) (QC.col B 2) + QC.dot (QC.col A 2) (QC.col B 1) = 0

lemma QC.copl_mat (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAA : QC.Rel A A) (hAB : QC.Rel A B)
    (hBB : QC.Rel B B) :
    QC.dot (QC.col A 0) (QC.cross (QC.col A 1) (QC.col B 1)) = 0 ∧
    QC.dot (QC.col A 2) (QC.cross (QC.col A 1) (QC.col B 1)) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := hAA
  obtain ⟨b1, b2, b3, b4⟩ := hBB
  obtain ⟨c1, c2, c3, c4⟩ := hAB
  have hp := QC.coplanar (QC.col A 1) (fun i => A i 0 + A i 2) (QC.col B 1)
    (fun i => B i 0 + B i 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination a1 - a2)
    (by simp only [QC.dot, QC.col] at *; linear_combination (a3 + a4) / 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination b1 - b2)
    (by simp only [QC.dot, QC.col] at *; linear_combination (b3 + b4) / 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination c1 - c2)
    (by simp only [QC.dot, QC.col] at *; linear_combination c3 + c4)
  have hm := QC.coplanar (QC.col A 1) (fun i => A i 0 - A i 2) (QC.col B 1)
    (fun i => B i 0 - B i 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination a1 + a2)
    (by simp only [QC.dot, QC.col] at *; linear_combination (a3 - a4) / 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination b1 + b2)
    (by simp only [QC.dot, QC.col] at *; linear_combination (b3 - b4) / 2)
    (by simp only [QC.dot, QC.col] at *; linear_combination c1 + c2)
    (by simp only [QC.dot, QC.col] at *; linear_combination c3 - c4)
  simp only [QC.dot, QC.col, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hp hm ⊢
  constructor
  · linear_combination (-1 / 2 : ℝ) * hp - (1 / 2 : ℝ) * hm
  · linear_combination (-1 / 2 : ℝ) * hp + (1 / 2 : ℝ) * hm

lemma QC.dot_zero_left (x : Fin 3 → ℝ) : QC.dot 0 x = 0 := by
  simp [QC.dot]

lemma QC.dot_cross_self (q n : Fin 3 → ℝ) : QC.dot q (QC.cross q n) = 0 := by
  simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma QC.dot_cross_self' (q n : Fin 3 → ℝ) : QC.dot n (QC.cross q n) = 0 := by
  simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma QC.lagrange (q n : Fin 3 → ℝ) :
    QC.dot (QC.cross q n) (QC.cross q n) = QC.dot q q * QC.dot n n - QC.dot q n ^ 2 := by
  simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma QC.dot_cross_swap (v a b : Fin 3 → ℝ) :
    QC.dot v (QC.cross b a) = - QC.dot v (QC.cross a b) := by
  simp only [QC.dot, QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma QC.cross_zero_left (b : Fin 3 → ℝ) : QC.cross 0 b = 0 := by
  funext i; fin_cases i <;> simp [QC.cross]

lemma QC.cross_ne_zero_left {a b : Fin 3 → ℝ} (h : QC.cross a b ≠ 0) : QC.dot a a ≠ 0 := by
  intro h'
  apply h
  rw [QC.eq_zero_of_dot_self h', QC.cross_zero_left]

lemma QC.cross_ne_zero_right {a b : Fin 3 → ℝ} (h : QC.cross a b ≠ 0) : QC.dot b b ≠ 0 := by
  intro h'
  apply h
  rw [QC.eq_zero_of_dot_self h']
  funext i; fin_cases i <;> simp [QC.cross]

lemma QC.normal_ne (q n : Fin 3 → ℝ) (hq : QC.dot q q ≠ 0) (hn : QC.dot n n ≠ 0)
    (hqn : QC.dot q n = 0) : QC.dot (QC.cross q n) (QC.cross q n) ≠ 0 := by
  rw [QC.lagrange, hqn]
  simpa using mul_ne_zero hq hn

lemma QC.pair (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAA : QC.Rel A A) (hAB : QC.Rel A B)
    (hBA : QC.Rel B A) (hBB : QC.Rel B B) (hn : QC.cross (QC.col A 1) (QC.col B 1) ≠ 0) :
    (QC.col A 2 = 0 ∧ QC.col B 2 = 0) ∨ (QC.col A 0 = 0 ∧ QC.col B 0 = 0) := by
  have hqa := QC.cross_ne_zero_left hn
  have hqb := QC.cross_ne_zero_right hn
  have hnn := QC.dot_self_ne_zero hn
  obtain ⟨hpa, hsa⟩ := QC.copl_mat A B hAA hAB hBB
  obtain ⟨hpb, hsb⟩ := QC.copl_mat B A hBB hBA hAA
  rw [QC.dot_cross_swap, neg_eq_zero] at hpb hsb
  obtain ⟨a1, a2, a3, a4⟩ := hAA
  obtain ⟨b1, b2, b3, b4⟩ := hBB
  obtain ⟨c1, c2, c3, c4⟩ := hAB
  set n := QC.cross (QC.col A 1) (QC.col B 1) with hn_def
  set pa := QC.col A 0
  set qa := QC.col A 1
  set sa := QC.col A 2
  set pb := QC.col B 0
  set qb := QC.col B 1
  set sb := QC.col B 2
  rw [QC.dot_comm qa pa] at a3
  rw [QC.dot_comm qa sa] at a4
  rw [QC.dot_comm sa pa] at a2
  rw [QC.dot_comm qb pb] at b3
  rw [QC.dot_comm qb sb] at b4
  rw [QC.dot_comm sb pb] at b2
  have hpaq : QC.dot pa qa = 0 := by linarith
  have hsaq : QC.dot sa qa = 0 := by linarith
  have hpsa : QC.dot pa sa = 0 := by linarith
  have hpbq : QC.dot pb qb = 0 := by linarith
  have hsbq : QC.dot sb qb = 0 := by linarith
  have hpsb : QC.dot pb sb = 0 := by linarith
  have hma := QC.normal_ne qa n hqa hnn (QC.dot_cross_self qa qb)
  have hmb := QC.normal_ne qb n hqb hnn (QC.dot_cross_self' qa qb)
  have ha := QC.perp_line qa n pa sa hpaq hpa hsaq hsa hpsa hma
  have hb := QC.perp_line qb n pb sb hpbq hpb hsbq hsb hpsb hmb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inr ⟨ha, hb⟩
  · exfalso
    rw [ha, QC.dot_zero_left, add_zero, QC.dot_comm] at c3
    have hpb0 : pb = 0 := QC.zero_of_perp qa qb pb c3 hpbq hnn
      (by rw [QC.dot_comm]; exact hpb)
    rw [hpb0, hb, QC.dot_zero_left] at b1
    exact hqb (by linarith)
  · exfalso
    rw [ha, QC.dot_zero_left, add_zero, QC.dot_comm] at c4
    have hsb0 : sb = 0 := QC.zero_of_perp qa qb sb c4 hsbq hnn
      (by rw [QC.dot_comm]; exact hsb)
    rw [hsb0, hb, QC.dot_zero_left] at b1
    exact hqb (by linarith)
  · exact Or.inl ⟨ha, hb⟩

lemma QC.parallel_scale (A C : Matrix (Fin 3) (Fin 3) ℝ) (hAA : QC.Rel A A) (hAC : QC.Rel A C)
    (hCC : QC.Rel C C) (hq : QC.dot (QC.col A 1) (QC.col A 1) ≠ 0)
    (hx : QC.cross (QC.col A 1) (QC.col C 1) = 0) :
    C = (QC.dot (QC.col A 1) (QC.col C 1) / QC.dot (QC.col A 1) (QC.col A 1)) • A := by
  set t := QC.dot (QC.col A 1) (QC.col C 1) / QC.dot (QC.col A 1) (QC.col A 1) with ht
  have x0 := congrFun hx 0
  have x1 := congrFun hx 1
  have x2 := congrFun hx 2
  simp only [QC.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, QC.col] at x0 x1 x2
  have htq : t * QC.dot (QC.col A 1) (QC.col A 1) = QC.dot (QC.col A 1) (QC.col C 1) := by
    rw [ht]; field_simp
  simp only [QC.dot, QC.col] at htq hq
  have hqc : ∀ i, C i 1 = t * A i 1 := by
    intro i
    apply mul_left_cancel₀ hq
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination x1 * A 2 1 - x2 * A 1 1 - A 0 1 * htq
    · simp only [Fin.mk_one]
      linear_combination x2 * A 0 1 - x0 * A 2 1 - A 1 1 * htq
    · simp only [Fin.reduceFinMk]
      linear_combination x0 * A 1 1 - x1 * A 0 1 - A 2 1 * htq
  have hsum : QC.dot (fun i => C i 0 - t * A i 0) (fun i => C i 0 - t * A i 0)
      + QC.dot (fun i => C i 2 - t * A i 2) (fun i => C i 2 - t * A i 2)
      = 2 * QC.dot (fun i => C i 1 - t * A i 1) (fun i => C i 1 - t * A i 1) := by
    obtain ⟨a1, -, -, -⟩ := hAA
    obtain ⟨b1, -, -, -⟩ := hAC
    obtain ⟨c1, -, -, -⟩ := hCC
    simp only [QC.dot, QC.col] at a1 b1 c1 ⊢
    linear_combination (-1 : ℝ) * c1 + (2 * t) * b1 - t ^ 2 * a1
  have hr : (fun i => C i 1 - t * A i 1) = 0 := by
    funext i; simp [hqc i]
  rw [hr, QC.dot_zero_left, mul_zero] at hsum
  have hu := QC.dot_self_nonneg (fun i => C i 0 - t * A i 0)
  have hw := QC.dot_self_nonneg (fun i => C i 2 - t * A i 2)
  have hu0 := QC.eq_zero_of_dot_self (show QC.dot (fun i => C i 0 - t * A i 0)
    (fun i => C i 0 - t * A i 0) = 0 by linarith)
  have hw0 := QC.eq_zero_of_dot_self (show QC.dot (fun i => C i 2 - t * A i 2)
    (fun i => C i 2 - t * A i 2) = 0 by linarith)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases j
  · have := congrFun hu0 i
    simp only [Pi.zero_apply] at this
    simp only [Fin.zero_eta]; linarith
  · exact hqc i
  · have := congrFun hw0 i
    simp only [Pi.zero_apply] at this
    simp only [Fin.reduceFinMk]; linarith

lemma QC.all_parallel {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (hrel : ∀ a b, QC.Rel (K a) (K b))
    (hp : ∑ a, QC.dot (QC.col (K a) 0) (QC.col (K a) 0) = 1)
    (hs : ∑ a, QC.dot (QC.col (K a) 2) (QC.col (K a) 2) = 1) (a b : Fin r) :
    QC.cross (QC.col (K a) 1) (QC.col (K b) 1) = 0 := by
  by_contra hn
  have hqa := QC.cross_ne_zero_left hn
  have hdiag := (hrel a a).1
  rcases QC.pair (K a) (K b) (hrel a a) (hrel a b) (hrel b a) (hrel b b) hn with
    ⟨hsa, -⟩ | ⟨hpa, -⟩
  · have hall : ∀ c, QC.col (K c) 2 = 0 := by
      intro c
      by_cases hc : QC.cross (QC.col (K a) 1) (QC.col (K c) 1) = 0
      · have e := QC.parallel_scale (K a) (K c) (hrel a a) (hrel a c) (hrel c c) hqa hc
        funext i
        have := congrFun hsa i
        simp only [QC.col, Pi.zero_apply] at this ⊢
        rw [e, Matrix.smul_apply, this, smul_zero]
      · rcases QC.pair (K a) (K c) (hrel a a) (hrel a c) (hrel c a) (hrel c c) hc with
          ⟨-, h⟩ | ⟨hpa, -⟩
        · exact h
        · exfalso
          rw [hpa, hsa, QC.dot_zero_left] at hdiag
          exact hqa (by linarith)
    simp only [hall, QC.dot_zero_left, Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  · have hall : ∀ c, QC.col (K c) 0 = 0 := by
      intro c
      by_cases hc : QC.cross (QC.col (K a) 1) (QC.col (K c) 1) = 0
      · have e := QC.parallel_scale (K a) (K c) (hrel a a) (hrel a c) (hrel c c) hqa hc
        funext i
        have := congrFun hpa i
        simp only [QC.col, Pi.zero_apply] at this ⊢
        rw [e, Matrix.smul_apply, this, smul_zero]
      · rcases QC.pair (K a) (K c) (hrel a a) (hrel a c) (hrel c a) (hrel c c) hc with
          ⟨hsa, -⟩ | ⟨-, h⟩
        · exfalso
          rw [hpa, hsa, QC.dot_zero_left] at hdiag
          exact hqa (by linarith)
        · exact h
    simp only [hall, QC.dot_zero_left, Finset.sum_const_zero] at hp
    exact zero_ne_one hp

lemma QC.core {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (hrel : ∀ a b, QC.Rel (K a) (K b))
    (hp : ∑ a, QC.dot (QC.col (K a) 0) (QC.col (K a) 0) = 1)
    (hq : ∑ a, QC.dot (QC.col (K a) 1) (QC.col (K a) 1) = 1)
    (hs : ∑ a, QC.dot (QC.col (K a) 2) (QC.col (K a) 2) = 1) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, ∃ t : Fin r → ℝ, ∀ a, K a = t a • V := by
  obtain ⟨a0, ha0⟩ : ∃ a0, QC.dot (QC.col (K a0) 1) (QC.col (K a0) 1) ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, Finset.sum_const_zero] at hq
    exact zero_ne_one hq
  exact ⟨K a0, fun c => QC.dot (QC.col (K a0) 1) (QC.col (K c) 1) /
      QC.dot (QC.col (K a0) 1) (QC.col (K a0) 1), fun c =>
    QC.parallel_scale (K a0) (K c) (hrel a0 a0) (hrel a0 c) (hrel c c) ha0
      (QC.all_parallel K hrel hp hs a0 c)⟩

lemma QC.kv_probe (A : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (j : Fin 3) :
    QutritCalibration.krausVector A (QutritCalibration.probe s) j =
      ((A j 1 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((A j 0 + s * A j 2) / 2 : ℝ) : ℂ) * Complex.I := by
  simp [QutritCalibration.krausVector, QutritCalibration.probe, Fin.sum_univ_three]
  ring

lemma QC.re_im_sum (x y x' y' : Fin 3 → ℝ)
    (h : ∑ j, ((x j : ℂ) + (y j : ℂ) * Complex.I) * ((x' j : ℂ) + (y' j : ℂ) * Complex.I) = 0) :
    (x 0 * x' 0 + x 1 * x' 1 + x 2 * x' 2) - (y 0 * y' 0 + y 1 * y' 1 + y 2 * y' 2) = 0 ∧
    (x 0 * y' 0 + x 1 * y' 1 + x 2 * y' 2) + (y 0 * x' 0 + y 1 * x' 1 + y 2 * x' 2) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [Fin.sum_univ_three] at h1 h2
  constructor <;> linarith

lemma QC.kappa_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma QC.kappa_ne : (Real.sqrt 2)⁻¹ ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact inv_ne_zero this.ne'

lemma QC.rel_of_freeze (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : ∑ j, QutritCalibration.krausVector A (QutritCalibration.probe 1) j *
      QutritCalibration.krausVector B (QutritCalibration.probe 1) j = 0)
    (h2 : ∑ j, QutritCalibration.krausVector A (QutritCalibration.probe (-1)) j *
      QutritCalibration.krausVector B (QutritCalibration.probe (-1)) j = 0) :
    QC.Rel A B := by
  simp only [QC.kv_probe] at h1 h2
  set κ := (Real.sqrt 2)⁻¹ with hκdef
  have hκ : κ * κ = 1 / 2 := QC.kappa_sq
  have hκ0 : κ ≠ 0 := QC.kappa_ne
  obtain ⟨r1, i1⟩ := QC.re_im_sum (fun j => A j 1 * κ) (fun j => (A j 0 + 1 * A j 2) / 2)
    (fun j => B j 1 * κ) (fun j => (B j 0 + 1 * B j 2) / 2) h1
  obtain ⟨r2, i2⟩ := QC.re_im_sum (fun j => A j 1 * κ) (fun j => (A j 0 + -1 * A j 2) / 2)
    (fun j => B j 1 * κ) (fun j => (B j 0 + -1 * B j 2) / 2) h2
  have t3 : κ * ((A 0 1 * B 0 0 + A 1 1 * B 1 0 + A 2 1 * B 2 0)
      + (A 0 0 * B 0 1 + A 1 0 * B 1 1 + A 2 0 * B 2 1)) = 0 := by
    linear_combination i1 + i2
  have t4 : κ * ((A 0 1 * B 0 2 + A 1 1 * B 1 2 + A 2 1 * B 2 2)
      + (A 0 2 * B 0 1 + A 1 2 * B 1 1 + A 2 2 * B 2 1)) = 0 := by
    linear_combination i1 - i2
  rw [mul_eq_zero] at t3 t4
  simp only [hκ0, false_or] at t3 t4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [QC.dot, QC.col]
    linear_combination 2 * r1 + 2 * r2
      - 4 * (A 0 1 * B 0 1 + A 1 1 * B 1 1 + A 2 1 * B 2 1) * hκ
  · simp only [QC.dot, QC.col]
    linear_combination -2 * r1 + 2 * r2
  · simp only [QC.dot, QC.col]
    linear_combination t3
  · simp only [QC.dot, QC.col]
    linear_combination t4

lemma QC.tp_entry {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (h : QutritCalibration.TracePreserving K) (j : Fin 3) :
    ∑ a, QC.dot (QC.col (K a) j) (QC.col (K a) j) = 1 := by
  have := congrFun (congrFun h j) j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at this
  simpa only [QC.dot, QC.col] using this

lemma QC.normalize {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (hTP : QutritCalibration.TracePreserving K) (V : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin r → ℝ)
    (hK : ∀ a, K a = t a • V) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℝ, ∃ c : Fin r → ℝ,
      U.transpose * U = 1 ∧ ∑ a, c a ^ 2 = 1 ∧ ∀ a, K a = c a • U := by
  have hsum : (∑ a, t a ^ 2) • (V.transpose * V) = 1 := by
    rw [← hTP, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hK a, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  set σ := ∑ a, t a ^ 2 with hσdef
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hσ : σ ≠ 0 := by
    intro h
    rw [h, zero_smul] at hsum
    have := congrFun (congrFun hsum 0) 0
    simp at this
  have hσp : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ)
  have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ0
  have hsqne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσp).ne'
  refine ⟨Real.sqrt σ • V, fun a => t a / Real.sqrt σ, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hsum]
  · simp_rw [div_pow, Real.sq_sqrt hσ0]
    rw [← Finset.sum_div, div_self hσ]
  · intro a
    rw [hK a, smul_smul, div_mul_cancel₀ _ hsqne]

lemma QC.kv_smul (c : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (ψ : Fin 3 → ℂ) (j : Fin 3) :
    QutritCalibration.krausVector (c • U) ψ j =
      (c : ℂ) * QutritCalibration.krausVector U ψ j := by
  simp [QutritCalibration.krausVector, Finset.mul_sum, mul_assoc]

lemma QC.orth_entry (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1) (k l : Fin 3) :
    ((U 0 k : ℂ) * U 0 l + U 1 k * U 1 l + U 2 k * U 2 l) = if k = l then 1 else 0 := by
  have := congrFun (congrFun hU k) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

lemma QC.orth_bil (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1) (ψ : Fin 3 → ℂ) :
    ∑ j, QutritCalibration.krausVector U ψ j * QutritCalibration.krausVector U ψ j =
      ∑ j, ψ j * ψ j := by
  have e00 := QC.orth_entry U hU 0 0
  have e01 := QC.orth_entry U hU 0 1
  have e02 := QC.orth_entry U hU 0 2
  have e11 := QC.orth_entry U hU 1 1
  have e12 := QC.orth_entry U hU 1 2
  have e22 := QC.orth_entry U hU 2 2
  simp only [ite_true, Fin.reduceEq, ite_false] at e00 e01 e02 e11 e12 e22
  simp only [QutritCalibration.krausVector, Fin.sum_univ_three]
  linear_combination (ψ 0 * ψ 0) * e00 + (2 * ψ 0 * ψ 1) * e01 + (2 * ψ 0 * ψ 2) * e02
    + (ψ 1 * ψ 1) * e11 + (2 * ψ 1 * ψ 2) * e12 + (ψ 2 * ψ 2) * e22

lemma QC.freezes_all {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin r → ℝ) (hU : U.transpose * U = 1)
    (hK : ∀ a, K a = c a • U) (ψ : QutritCalibration.Vector)
    (hψ : QutritCalibration.IsProbe ψ) : QutritCalibration.Freezes K ψ := by
  intro a b
  simp_rw [hK a, hK b, QC.kv_smul]
  have e := QC.orth_bil U hU ψ
  rw [hψ.2] at e
  calc ∑ j, (c a : ℂ) * QutritCalibration.krausVector U ψ j *
        ((c b : ℂ) * QutritCalibration.krausVector U ψ j)
      = (c a : ℂ) * c b * ∑ j, QutritCalibration.krausVector U ψ j *
          QutritCalibration.krausVector U ψ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    _ = 0 := by rw [e, mul_zero]

lemma QC.conj_smul (c : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (X : QutritCalibration.ComplexMatrix) :
    QutritCalibration.conjugateBy (c • U) X =
      ((c ^ 2 : ℝ) : ℂ) • QutritCalibration.conjugateBy U X := by
  have h1 : (c • U).map Complex.ofReal = (c : ℂ) • U.map Complex.ofReal := by
    ext i j; simp
  have h2 : (c • U).transpose.map Complex.ofReal = (c : ℂ) • U.transpose.map Complex.ofReal := by
    ext i j; simp
  unfold QutritCalibration.conjugateBy
  rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast; ring_nf

lemma QC.orth_conj {r : ℕ} (K : Fin r → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin r → ℝ) (hU : U.transpose * U = 1)
    (hc : ∑ a, c a ^ 2 = 1) (hK : ∀ a, K a = c a • U) :
    QutritCalibration.IsOrthogonalConjugation K := by
  refine ⟨U, hU, fun X => ?_⟩
  simp_rw [hK, QC.conj_smul]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hc, Complex.ofReal_one, one_smul]

lemma QC.probe_of_real (x y : Fin 3 → ℝ) (hx : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 / 2)
    (hy : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 / 2)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) :
    QutritCalibration.IsProbe (fun j => (x j : ℂ) + (y j : ℂ) * Complex.I) := by
  constructor
  · apply Complex.ext <;> simp [Fin.sum_univ_three] <;> linarith
  · apply Complex.ext <;> simp [Fin.sum_univ_three] <;> linarith

lemma QC.real_of_probe (ψ : QutritCalibration.Vector) (h : QutritCalibration.IsProbe ψ) :
    (ψ 0).re * (ψ 0).re + (ψ 1).re * (ψ 1).re + (ψ 2).re * (ψ 2).re = 1 / 2 ∧
    (ψ 0).im * (ψ 0).im + (ψ 1).im * (ψ 1).im + (ψ 2).im * (ψ 2).im = 1 / 2 ∧
    (ψ 0).re * (ψ 0).im + (ψ 1).re * (ψ 1).im + (ψ 2).re * (ψ 2).im = 0 := by
  obtain ⟨h1, h2⟩ := h
  have a1 := congrArg Complex.re h1
  have a2 := congrArg Complex.re h2
  have a3 := congrArg Complex.im h2
  simp [Fin.sum_univ_three] at a1 a2 a3
  refine ⟨by linarith, by linarith, by linarith⟩

lemma QC.probe_eq (s : ℝ) :
    QutritCalibration.probe s = fun j => ((![0, (Real.sqrt 2)⁻¹, 0] : Fin 3 → ℝ) j : ℂ)
      + ((![1 / 2, 0, s / 2] : Fin 3 → ℝ) j : ℂ) * Complex.I := by
  funext j
  fin_cases j <;> simp [QutritCalibration.probe] <;> ring

lemma QC.probe_isProbe (s : ℝ) (hs : s * s = 1) :
    QutritCalibration.IsProbe (QutritCalibration.probe s) := by
  rw [QC.probe_eq]
  have hκ := QC.kappa_sq
  apply QC.probe_of_real
  · simp; linear_combination hκ
  · simp; linear_combination hs / 4
  · simp

lemma QC.main {r : ℕ} (K : Fin r → QutritCalibration.RealMatrix)
    (hTP : QutritCalibration.TracePreserving K)
    (hF1 : QutritCalibration.Freezes K (QutritCalibration.probe 1))
    (hF2 : QutritCalibration.Freezes K (QutritCalibration.probe (-1))) :
    (∀ ψ : QutritCalibration.Vector, QutritCalibration.IsProbe ψ →
      QutritCalibration.Freezes K ψ) ∧ QutritCalibration.IsOrthogonalConjugation K := by
  have hrel : ∀ a b, QC.Rel (K a) (K b) := fun a b => QC.rel_of_freeze _ _ (hF1 a b) (hF2 a b)
  obtain ⟨V, t, hK⟩ := QC.core K hrel (QC.tp_entry K hTP 0) (QC.tp_entry K hTP 1)
    (QC.tp_entry K hTP 2)
  obtain ⟨U, c, hU, hc, hK'⟩ := QC.normalize K hTP V t hK
  exact ⟨fun ψ hψ => QC.freezes_all K U c hU hK' ψ hψ, QC.orth_conj K U c hU hc hK'⟩

noncomputable def QC.projP (ψ : QutritCalibration.Vector) : QutritCalibration.RealMatrix :=
  Matrix.of fun i j => 2 * ((ψ i).re * (ψ j).re + (ψ i).im * (ψ j).im)

noncomputable def QC.kr2 (ψ : QutritCalibration.Vector) : Fin 2 → QutritCalibration.RealMatrix :=
  ![QC.projP ψ, 1 - QC.projP ψ]

lemma QC.projP_symm (ψ : QutritCalibration.Vector) : (QC.projP ψ).transpose = QC.projP ψ := by
  ext i j; simp [QC.projP]; ring

lemma QC.projP_sq (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    QC.projP ψ * QC.projP ψ = QC.projP ψ := by
  obtain ⟨hu, hv, huv⟩ := QC.real_of_probe ψ hψ
  ext i j
  simp only [QC.projP, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination (4 * (ψ i).re * (ψ j).re) * hu + (4 * (ψ i).im * (ψ j).im) * hv
    + (4 * ((ψ i).re * (ψ j).im + (ψ i).im * (ψ j).re)) * huv

lemma QC.kr2_tp (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    QutritCalibration.TracePreserving (QC.kr2 ψ) := by
  unfold QutritCalibration.TracePreserving
  rw [Fin.sum_univ_two]
  simp only [QC.kr2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hPP := QC.projP_sq ψ hψ
  have hs := QC.projP_symm ψ
  rw [Matrix.transpose_sub, Matrix.transpose_one, hs, hPP, sub_mul, mul_sub, mul_sub, hPP,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  abel

lemma QC.kv_sub (A B : QutritCalibration.RealMatrix) (ψ : QutritCalibration.Vector) (j : Fin 3) :
    QutritCalibration.krausVector (A - B) ψ j =
      QutritCalibration.krausVector A ψ j - QutritCalibration.krausVector B ψ j := by
  simp [QutritCalibration.krausVector, sub_mul, Finset.sum_sub_distrib]

lemma QC.kv_one (ψ : QutritCalibration.Vector) (j : Fin 3) :
    QutritCalibration.krausVector 1 ψ j = ψ j := by
  simp only [QutritCalibration.krausVector, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma QC.kv_projP (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) (j : Fin 3) :
    QutritCalibration.krausVector (QC.projP ψ) ψ j = ψ j := by
  obtain ⟨hu, hv, huv⟩ := QC.real_of_probe ψ hψ
  apply Complex.ext
  · simp only [QutritCalibration.krausVector, QC.projP, Matrix.of_apply, Fin.sum_univ_three,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (2 * (ψ j).re) * hu + (2 * (ψ j).im) * huv
  · simp only [QutritCalibration.krausVector, QC.projP, Matrix.of_apply, Fin.sum_univ_three,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (2 * (ψ j).re) * huv + (2 * (ψ j).im) * hv

lemma QC.kr2_freezes (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    QutritCalibration.Freezes (QC.kr2 ψ) ψ := by
  have h0 : ∀ j, QutritCalibration.krausVector (QC.kr2 ψ 0) ψ j = ψ j := by
    intro j; simp only [QC.kr2, Matrix.cons_val_zero]; exact QC.kv_projP ψ hψ j
  have h1 : ∀ j, QutritCalibration.krausVector (QC.kr2 ψ 1) ψ j = 0 := by
    intro j
    simp only [QC.kr2, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [QC.kv_sub, QC.kv_one, QC.kv_projP ψ hψ, sub_self]
  intro a b
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, h0]; exact hψ.2
  · simp [h1]
  · simp [h1]
  · simp [h1]

noncomputable def QC.chi (ψ : QutritCalibration.Vector) : QutritCalibration.Vector :=
  fun j => ((ψ j).re : ℂ) +
    ((2 * QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im) j * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      Complex.I

lemma QC.normal_facts (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    QC.dot (QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im))
        (QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im)) = 1 / 4 ∧
    QC.dot (fun k => (ψ k).re) (QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im)) = 0 ∧
    QC.dot (fun k => (ψ k).im) (QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im)) = 0 := by
  obtain ⟨hu, hv, huv⟩ := QC.real_of_probe ψ hψ
  refine ⟨?_, QC.dot_cross_self _ _, QC.dot_cross_self' _ _⟩
  rw [QC.lagrange]
  simp only [QC.dot]
  rw [hu, hv, huv]
  norm_num

lemma QC.chi_probe (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    QutritCalibration.IsProbe (QC.chi ψ) := by
  obtain ⟨hu, -, -⟩ := QC.real_of_probe ψ hψ
  obtain ⟨hn, hun, -⟩ := QC.normal_facts ψ hψ
  have hκ := QC.kappa_sq
  set n := QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im)
  set κ := (Real.sqrt 2)⁻¹
  simp only [QC.dot] at hn hun
  exact QC.probe_of_real (fun k => (ψ k).re) (fun j => 2 * n j * κ) hu
    (by linear_combination (4 * κ * κ) * hn + hκ)
    (by linear_combination (2 * κ) * hun)

lemma QC.kv_projP_chi (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ)
    (j : Fin 3) :
    QutritCalibration.krausVector (QC.projP ψ) (QC.chi ψ) j = ((ψ j).re : ℂ) := by
  obtain ⟨hu, -, huv⟩ := QC.real_of_probe ψ hψ
  obtain ⟨-, hun, hvn⟩ := QC.normal_facts ψ hψ
  set n := QC.cross (fun k => (ψ k).re) (fun k => (ψ k).im)
  set κ := (Real.sqrt 2)⁻¹
  simp only [QC.dot] at hun hvn
  apply Complex.ext
  · simp only [QutritCalibration.krausVector, QC.projP, QC.chi, Matrix.of_apply,
      Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (2 * (ψ j).re) * hu + (2 * (ψ j).im) * huv
  · simp only [QutritCalibration.krausVector, QC.projP, QC.chi, Matrix.of_apply,
      Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (4 * κ * (ψ j).re) * hun + (4 * κ * (ψ j).im) * hvn

lemma QC.chi_not_frozen (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    ¬ QutritCalibration.Freezes (QC.kr2 ψ) (QC.chi ψ) := by
  intro hF
  have h := hF 0 0
  obtain ⟨hu, -, -⟩ := QC.real_of_probe ψ hψ
  simp only [QC.kr2, Matrix.cons_val_zero, QC.kv_projP_chi ψ hψ] at h
  have := congrArg Complex.re h
  simp [Fin.sum_univ_three] at this
  linarith

lemma QC.single (ψ : QutritCalibration.Vector) (hψ : QutritCalibration.IsProbe ψ) :
    ∃ K : Fin 2 → QutritCalibration.RealMatrix, QutritCalibration.TracePreserving K ∧
      QutritCalibration.Freezes K ψ ∧
      ∃ χ : QutritCalibration.Vector, QutritCalibration.IsProbe χ ∧
        ¬ QutritCalibration.Freezes K χ :=
  ⟨QC.kr2 ψ, QC.kr2_tp ψ hψ, QC.kr2_freezes ψ hψ, QC.chi ψ, QC.chi_probe ψ hψ,
    QC.chi_not_frozen ψ hψ⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨QC.probe_isProbe 1 (by norm_num), QC.probe_isProbe (-1) (by norm_num),
    fun _ K hTP hF1 hF2 => QC.main K hTP hF1 hF2, QC.single⟩
