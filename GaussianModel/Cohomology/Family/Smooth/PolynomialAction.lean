import GaussianModel.Cohomology.Family.Smooth.HomogeneousMatrices
import GaussianModel.Cohomology.Family.Smooth.Hall
import GaussianModel.Cohomology.Classes.ModuleProduct

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Finset Function CategoryTheory RamanujanBound RamanujanBound.Variety
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField)
open AddMonoidAlgebra (single)
variable {k R J ι κ μ : Type} [Field k] [Fintype J] [Fintype ι] [Fintype κ]

variable (k) in
def xm (m : J →₀ ℕ) : (space k J).A := MvPolynomial.monomial m 1

@[simp] theorem monomialForm_zero : xm k (0 : J →₀ ℕ) = 1 := rfl
theorem monomialForm_add (m l : J →₀ ℕ) : xm k (m + l) = xm k m * xm k l := ((MvPolynomial.monomial_mul_monomial ..).trans (by rw [mul_one]; rfl)).symm
theorem monomialForm_mem_deg (m : J →₀ ℕ) : xm k m ∈ (space k J).deg (wt m) := MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

theorem monomial_smul_mem_deg {E : (space k J).Mod} {v : E} {a b : ℤ} {m : J →₀ ℕ} (h : v ∈ E.deg a) (e : wt m + a = b) : xm k m • v ∈ E.deg b := E.smul_mem' (monomialForm_mem_deg m) h e

variable [OpField R] [Algebra k R] {E F K L N : (space k J).Rep R} {S : Set Site} (j : R →+* Far R S) {α : ι → ℤ} {β : κ → ℤ} {A : Matrix ι κ (Pol R J)} {a b n : ℤ}

variable (E) in
def mon (m : J →₀ ℕ) : E →ₗ[R] E := ⟨⟨(xm k m • ·), smul_add _⟩, fun _ _ => smul_comm ..⟩

@[simp] theorem mon_apply (m) (v : E) : mon E m v = xm k m • v := rfl

variable (E a) in
def inPart : E.Part a →ₗ[R] E := ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem inPart_apply (v) : inPart E a v = v.1 := rfl

variable (E a) in
def toPart : E →ₗ[R] E.Part a := ⟨⟨fun v => ⟨E.proj a v, E.proj_mem ..⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r v => Rep.Part.ext <|
  E.proj_comm E.toMod (E.act r) (e := id) injective_id (fun _ _ => E.act_mem r) ..⟩

variable (E) in
class Tame : Prop where
  finite (a : ℤ) : Module.Finite R (E.Part a)
  projective (a : ℤ) : Module.Projective R (E.Part a)

attribute [instance] Tame.finite Tame.projective

variable (E) in
theorem Tame.countableDualBasis [Tame E] : HasCountableDualBasis R E := by
  classical
  let e : (Π₀ a : ℤ, E.Part a) →ₗ[R] E := DFinsupp.lsum ℕ (inPart E)
  have p x a : toPart E a (e x) = x a := by
    suffices toPart E a ∘ₗ e = DFinsupp.lapply a from congr($this x)
    refine DFinsupp.lhom_ext fun b v => Rep.Part.ext ?_
    obtain rfl | n := eq_or_ne b a
    · simpa [e, toPart] using E.proj_of_mem v.2
    · simpa [e, toPart, n] using E.proj_of_ne v.2 n
  have gen (T : Submodule R E) (h : ∀ a v, inPart E a v ∈ T) : ∀ v, v ∈ T := E.induction (fun a v m => h a ⟨v, m⟩) fun _ _ => add_mem
  choose s h using fun a : ℤ => (Tame.finite (E := E) a).1
  refine countableDualBasis_iff.2 ⟨.of_equiv (.ofBijective e ⟨fun x y h => DFinsupp.ext fun a => by rw [← p, h, p], gen e.range fun a v => ⟨.single a v, by simp [e]⟩⟩),
    ⋃ a, inPart E a '' s a, Set.countable_iUnion fun a => (s a).countable_toSet.image _, Submodule.eq_top_iff'.2 (gen _ fun a v => ?_)⟩
  exact Submodule.span_mono (Set.subset_iUnion _ a) (Submodule.apply_mem_span_image_of_mem_span _ (h a ▸ trivial))

variable (E S) in
structure Lives : Prop where
  countableDualBasis : HasCountableDualBasis R E
  acts : Acts R E S
  mon (m : J →₀ ℕ) : Fixed S (mon E m)
  part (a : ℤ) : Fixed S (inPart E a)

variable (S) in
def Keeps (u : E ⟶ F) : Prop := Fixed S u.lin

variable (E) in
def rmul : Pol R J →+ E →ₗ[R] E := (Finsupp.liftAddHom fun m => .mk' (fun c => mon E m ∘ₗ spect E (j c).1) fun _ _ => by ext; simp).comp
  AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem rmul_single (m c) (v : E) : rmul E j (single m c) v = xm k m • spect E (j c).1 v := by simp [rmul]

variable (E) in
def vm : Matrix ι κ (Pol R J) →+ (ι → E) →+ κ → E :=
  .mk' (fun A => .mk' (fun v t => ∑ s, rmul E j (A s t) (v s)) fun _ _ => by ext; simp [sum_add_distrib]) fun _ _ => by ext; simp [sum_add_distrib]

omit [Fintype κ] in
theorem vecMulAction_apply (v : ι → E) (t) : vm E j A v t = ∑ s, rmul E j (A s t) (v s) := rfl

variable (E) in
def IsHomogeneousVector (α : ι → ℤ) (v : ι → E) : Prop := ∀ s, v s ∈ E.deg (α s)

variable {j}

theorem Lives.rmul_mul (h : Lives E S) (f g) (v : E) : rmul E j (f * g) v = rmul E j g (rmul E j f v) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ p q => simp [add_mul, p, q]
  | single m c => induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ p q => simp only [mul_add, map_add, LinearMap.add_apply, p, q]
    | single l d => have := h.mon m (j d); simp only [mon_apply] at this; simp [← this, h.acts _ _ _, add_comm m, monomialForm_add, mul_smul]

theorem Lives.mul (h : Lives E S) (A : Matrix ι κ (Pol R J)) (B : Matrix κ μ _) (v) : vm E j B (vm E j A v) = vm E j (A * B) v := by
  ext; simpa [vecMulAction_apply, Matrix.mul_apply, h.rmul_mul] using sum_comm

theorem Lives.one [DecidableEq ι] (h : Lives E S) (v) : vm E j (1 : Matrix ι ι _) v = v := by
  ext t; rw [vecMulAction_apply, sum_eq_single t] <;> simp +contextual [AddMonoidAlgebra.one_def, h.countableDualBasis.one]

theorem Lives.spect_mem (h : Lives E S) (c : Far R S) {v : E} (m : v ∈ E.deg a) : spect E c.1 v ∈ E.deg a := h.part a c ⟨v, m⟩ ▸ Rep.Part.mem _

omit [Fintype κ] in
theorem Lives.mem (h : Lives E S) (g : Graded α β A) {v} (m : IsHomogeneousVector E α v) : IsHomogeneousVector E β (vm E j A v) := fun t => sum_mem fun s _ => by
  have := g s t
  generalize A s t = f at this
  induction this with
  | zero => simp
  | add _ _ p q => simpa using add_mem p q
  | single c e => rw [rmul_single]; exact monomial_smul_mem_deg (h.spect_mem _ (m s)) (by omega)

omit [Fintype ι] in
theorem IsHomogeneousVector.lift {u : E ⟶ F} {v} (h : IsHomogeneousVector F α v) (r : ∀ s, ∃ x, u x = v s) : ∃ x, IsHomogeneousVector E α x ∧ (fun s => u (x s)) = v := by
  choose x m e using fun s => Mod.exists_preimage u.mod (h s) (r s)
  exact ⟨x, m, funext e⟩

end GaussianCohomology.Family.Smooth
