import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
def FixesVector (π : Representation ℂ G V) (H : Subgroup G) (v : V) : Prop := ∀ h ∈ H, π h v = v

end ArtinGaloisProofs.f41
