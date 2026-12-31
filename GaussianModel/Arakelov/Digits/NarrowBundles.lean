import GaussianModel.Arakelov.Digits.Cubes

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)

section
variable {R Λ M : Type} [CommRing R] [Fintype Λ] [DecidableEq Λ] [Fintype M] [DecidableEq M]

def kron : (Λ → Matrix M M R) →* Matrix (Λ → M) (Λ → M) R where
  toFun f := .of fun p q => ∏ l, f l (p l) (q l)
  map_one' := by ext; simp [Matrix.one_apply, prod_boole, funext_iff]
  map_mul' f g := by ext; simp [Matrix.mul_apply, prod_univ_sum, prod_mul_distrib]

theorem kron_map {R' F : Type} [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (φ : F) (f : Λ → Matrix M M R) : (kron f).map φ = kron fun l => (f l).map φ := by ext; simp [kron]

def legs (s : Finset Λ) : Matrix M M R →* Matrix (Λ → M) (Λ → M) R := kron.comp (.pi fun l => if l ∈ s then .id _ else 1)

theorem legs_apply (s : Finset Λ) (f : Matrix M M R) : legs s f = kron fun l => if l ∈ s then f else 1 := congrArg kron (funext fun l => by by_cases l ∈ s <;> simp [*])

theorem legs_map {R' F : Type} [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (φ : F) (s : Finset Λ) (f : Matrix M M R) : (legs s f).map φ = legs s (f.map φ) := by
  simp [legs_apply, kron_map, apply_ite (Matrix.map · φ)]

theorem legs_entry (s : Finset Λ) (f : Matrix M M R) (p q) : legs s f p q = if ∀ l ∉ s, p l = q l then ∏ l ∈ s, f (p l) (q l) else 0 := by
  simp [legs_apply, kron, show ∀ (c) [Decidable c] (f g : Matrix M M R) a b, (if c then f else g) a b = if c then f a b else g a b by intros; split <;> rfl, prod_ite (p := (· ∈ s)), Matrix.one_apply, prod_boole]

attribute [irreducible] legs
end

theorem digits_legs {R I J : Type} [CommRing R] {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] {u : I → ℕ} {n : J → ℕ} {f : ∀ i, Matrix (M i) (M i) R}
    (h : Digits₂ u f) (φ : J → I) {Λ : J → Type} [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] (s : ∀ j, Finset (Λ j)) (short : Short n fun j => card (Λ j) * (u (φ j) + 1)) :
    Digits₂ n fun j => legs (s j) (f (φ j)) := .of fun ψ p q => by
  obtain ⟨T, C, h⟩ := h
  simp only [legs_entry]
  refine .ite (.cost_digits_of_hasFewDigits T.finite_toSet ?_ fun j => .prod fun l _ => h _ _ ⟨_, _, rfl⟩) (.const 0)
  simpa only [prod_const, ← pow_mul'] using ((short.comp ψ).mono fun j => Nat.mul_le_mul_right _ (s (ψ j)).card_le_univ).pow C

namespace Setup
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {n u : I → ℕ+} {b : X.G}

section
variable {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] {w : I → X.G} {N : S.𝒜.ι → S.𝒜.ι → ∀ i, Matrix (M i) (M i) X.A}

variable (S n w N) in
structure Cocycle : Prop where
  maps (α β) : Maps X n w (N α β)
  out (α) : ∃ H : ∀ i, Matrix (M i) (M i) (S.R α), Digits₂ (n ·) H ∧ ∀ i, H i * (N α α i).map (S.π α) = 1 ∧
    ∀ β δ, (N β δ i).map (S.π α) = (N β α i).map (S.π α) * H i * (N α δ i).map (S.π α)

variable (S N) in
def glued (i) := S.𝒜.range (.of fun (p q : S.𝒜.ι × M i) => N p.1 q.1 i p.2 q.2)

theorem Cocycle.mem (h : S.Cocycle n w N) {i α v} : v ∈ S.glued N i α ↔ ∃ y, ∀ β, (v ⟨β, ·⟩) = y ᵥ* (N α β i).map (S.π α) := by
  obtain ⟨H, -, eq⟩ := h.out α
  have sum (v β) : (S.𝒜.lin α (.of fun (p q : S.𝒜.ι × M i) => N p.1 q.1 i p.2 q.2) v ⟨β, ·⟩) = ∑ δ, (v ⟨δ, ·⟩) ᵥ* (N δ β i).map (S.π α) := by
    ext; simp [vecMul, dotProduct, Fintype.sum_prod_type]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨∑ δ, (v ⟨δ, ·⟩) ᵥ* ((N δ α i).map (S.π α) * H i), fun β => by simp only [sum, sum_vecMul, vecMul_vecMul, ← (eq i).2]⟩
  · exact fun ⟨y, e⟩ => ⟨fun p => (Pi.single α y : _ → _ → _) p.1 p.2, funext fun p => congrFun ((sum _ p.1).trans
      ((Fintype.sum_eq_single α (by simp +contextual [← Pi.zero_def])).trans (.trans (by simp) (e p.1).symm))) p.2⟩

variable [CardHasFewDigits (n ·) M]

theorem Cocycle.bundle (h : S.Cocycle n w N) : IsBundle n (S.glued N) := ⟨fun i => .range fun p q => (h.maps p.1 q.1).2 i p.2 q.2, fun α => by
  obtain ⟨H, hH, eq⟩ := h.out α
  refine (Framed.top (V := M)).retract (fun i => S.𝒜.lin α (.of fun (p : M i) (q : S.𝒜.ι × M i) => N α q.1 i p q.2)) (fun i => (H i).vecMulLinear ∘ₗ .funLeft _ _ (α, ·))
    (.vecMul (.map (.blocks (h.maps α · |>.1) fun i p (q : S.𝒜.ι × M i) => ⟨q.1, p, q.2, rfl⟩) _)) ((Tidy.vecMul hH).comp (.index _)) (fun i y _ => h.mem.2 ⟨y, fun _ => rfl⟩)
    fun i v m => ⟨trivial, ?_⟩
  obtain ⟨y, e⟩ := h.mem.1 m
  rw [show ((H i).vecMulLinear ∘ₗ .funLeft _ _ (α, ·)) v = y from (congrArg (· ᵥ* H i) (e α)).trans (by simp [mul_eq_one_comm.1 (eq i).1])]
  exact funext fun p => (congrFun (e p.1) p.2).symm⟩

omit [CardHasFewDigits (n ·) M] in
theorem Cocycle.power (h : S.Cocycle u w N) {Λ : I → Type} [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] (s : ∀ j, Finset (Λ j))
    (short : Short (n ·) fun j => card (Λ j) * (u j + 1)) : S.Cocycle n (fun j => #(s j) • w j) fun α β j => legs (s j) (N α β j) :=
  ⟨fun α β => ⟨digits_legs (h.maps α β).1 (fun j => j) s short, fun j p q => by
    rw [legs_entry]; split; exacts [by simpa using SetLike.prod_mem_graded X.deg _ _ fun l (_ : l ∈ s j) => (h.maps α β).2 _ (p l) (q l), zero_mem _]⟩,
    fun α => have ⟨H, hH, eq⟩ := h.out α; ⟨_, digits_legs hH (fun j => j) s short, fun j => by simp only [legs_map, ← map_mul, (eq _).1, ← (eq _).2]; simp⟩⟩
end

section
variable {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] [slim : CardHasFewDigits (u ·) M] {w a : I → X.G} {N : S.𝒜.ι → S.𝒜.ι → ∀ i, Matrix (M i) (M i) X.A}
  {Λ : I → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] (h : S.Cocycle u w N) (short : Short (n ·) fun i => card (Λ i) * (u i + 1))
include short

omit [∀ i, DecidableEq (M i)] in
theorem slim_family_pi : CardHasFewDigits (n ·) fun i => Λ i → M i := have ⟨C, l⟩ := slim.1; ⟨(short.pow C).mono fun i => by rw [Fintype.card_fun, pow_mul']; gcongr; exact l i⟩

variable (S N) in
abbrev power (s : ∀ i, Finset (Λ i)) := S.glued fun α β i => legs (s i) (N α β i)

include h

theorem Cocycle.same (s t : ∀ i, Finset (Λ i)) (eq : ∀ i, #(s i) = #(t i)) (ha : Twist n b a) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r fun m => S.𝒜.ι × (Λ (p m) → M (p m))], ν.at r p (S.power N s) a = ν.at r p (S.power N t) a := by
  have := slim_family_pi (M := M) short
  choose σ image using fun i => Equiv.Perm.exists_map_finset_eq _ _ (eq i)
  let φ (i) := (σ i).arrowCongr (.refl (M i))
  refine count_equiv (fun i => .prodCongr (.refl _) (φ i).symm) (h.power s short).bundle (h.power t short).bundle ha fun i α v => ?_
  have (f : Matrix _ _ (S.R α)) (y q) : ((y ∘ (φ i).symm) ᵥ* legs (t i) f) (φ i q) = (y ᵥ* legs (s i) f) q :=
    .symm (Fintype.sum_equiv (φ i) _ _ fun p => by simp only [legs_apply]; exact congrArg₂ _ (by simp) (Fintype.prod_equiv (σ i) _ _ (by simp [φ, ← image])))
  refine (h.power t short).mem.trans (.trans (((φ i).arrowCongr (.refl _)).exists_congr fun y => forall_congr' fun β => ?_).symm (h.power s short).mem.symm)
  simp only [funext_iff, legs_map]
  exact (φ i).forall_congr fun q => by simp [← this]; rfl

theorem Cocycle.single (l : ∀ i, Λ i) (ha : Twist n b a) : ∀ᶠ ν in S.counts b, ∀ r s p t, Path ν.l n p → Small ν.l r (M <| p ·) →
    Tendsto (fun m : ℕ+ => (card ({j // j ≠ l (p m)} → M (p m)) / m ^ s : ℝ)) ν.l (𝓝 t) → ν.at (r + s) p (S.power N ({l ·})) a = t * ν.at r p (S.glued N) a := by
  have := slim_family_pi (M := M) short
  have := slim_family_pi (n := n) (u := u) (M := M) (Λ := fun i => {j // j ≠ l i}) (short.mono fun i => by gcongr; exact Fintype.card_subtype_le _)
  have le : Short (n ·) (u ·) := short.mono fun i => by have := Fintype.card_pos_iff.2 ⟨l i⟩; nlinarith
  have : CardHasFewDigits (n ·) M := have ⟨C, l⟩ := slim.1; ⟨((le.add (.const 1)).pow C).mono l⟩
  have wide : S.Cocycle n w N := ⟨fun α β => ⟨(h.1 α β).1.unit le, (h.1 α β).2⟩, fun α => (h.2 α).imp fun _ p => ⟨p.1.unit le, p.2⟩⟩
  have pow := h.power ({l ·}) short
  let φ (i) := Equiv.funSplitAt (l i) (M i)
  refine ((Rule.times (fun i => {j // j ≠ l i} → M i) wide.bundle ha).holds.and (count_equiv (fun i => (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (φ i).symm))
    pow.bundle (bundle_copies wide.bundle) ha fun i α v => ?_)).mono fun ν h r s p t path small lim => ?_
  · have (f : Matrix _ _ (S.R α)) (y q z) : (y ᵥ* legs {l i} f) ((φ i).symm (q, z)) = ((fun p => y ((φ i).symm (p, z))) ᵥ* f) q := by
      refine ((φ i).symm.sum_comp _).symm.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun p _ => (Fintype.sum_eq_single z fun z' ne => ?_).trans ?_))
      · obtain ⟨j, ne⟩ := Function.ne_iff.1 ne
        exact mul_eq_zero_of_right _ ((legs_entry ..).trans (ite_eq_right fun h => ne (by simpa [φ, j.2] using h j)))
      · simp +contextual [legs_entry, φ]
    refine .trans ?_ pow.mem.symm
    simp only [mem_copies, h.mem, Classical.skolem, funext_iff, legs_map, (φ i).symm.surjective.forall, Prod.forall, id, this]
    exact ⟨fun ⟨y, e⟩ => ⟨fun q => y (φ i q).2 (φ i q).1, fun β q z => by simpa using e z β q⟩, fun ⟨y, e⟩ => ⟨_, fun z β q => e β q z⟩⟩
  have : Small ν.l (r + s) fun m => Λ (p m) → M (p m) := ⟨by simpa only [Fintype.card_congr (φ _)] using (small.prod (.of_tendsto lim)).1⟩
  exact (h.2 _ p path).trans (h.1 r s p t path inferInstance lim)
end

variable {n u : ℕ × J → ℕ+} {a w : ℕ × J → X.G} {M : ℕ × J → Type} [∀ i, Fintype (M i)]

variable (S J) in
abbrev Steps := {i : (ℕ × J) × ℕ // i.2 ≤ card S.𝒜.ι * (i.1.1 + 1) + 1}

variable (ha : Twist n b a) (hw : ShortDeg (n ·) fun i => (i.1 + 1) • w i) (pos : ∀ i, 0 ≤ e.degree (w i))
include ha hw pos

end Setup
end Arakelov.Digit
