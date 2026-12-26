import Std

namespace Arena

-- Damage spends shield first. Nat subtraction saturates at zero.
def shieldAfter (shield damage : Nat) : Nat := shield - damage

def healthAfter (health shield damage : Nat) : Nat :=
  health - (damage - shield)

theorem remainingPool (health shield damage : Nat) :
    healthAfter health shield damage + shieldAfter shield damage =
      health + shield - damage := by
  unfold healthAfter shieldAfter
  omega

def encounter (name : String) (health shield damage : Nat) : IO Unit :=
  IO.println s!"LUAN_EXPORT {name} health={healthAfter health shield damage} shield={shieldAfter shield damage}"

#eval encounter "Glancing" 100 40 15
#eval encounter "Heavy" 100 40 65
#eval encounter "Overkill" 100 40 200

end Arena
