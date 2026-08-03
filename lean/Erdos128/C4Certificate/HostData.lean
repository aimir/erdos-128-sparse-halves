import Erdos128.C4Certificate.HostChecks.Host0
import Erdos128.C4Certificate.HostChecks.Host1
import Erdos128.C4Certificate.HostChecks.Host2
import Erdos128.C4Certificate.HostChecks.Host3
import Erdos128.C4Certificate.HostChecks.Host4
import Erdos128.C4Certificate.HostChecks.Host5
import Erdos128.C4Certificate.HostChecks.Host6
import Erdos128.C4Certificate.HostChecks.Host7
import Erdos128.C4Certificate.HostChecks.Host8
import Erdos128.C4Certificate.HostChecks.Host9
import Erdos128.C4Certificate.HostChecks.Host10
import Erdos128.C4Certificate.HostChecks.Host11
import Erdos128.C4Certificate.HostChecks.Host12
import Erdos128.C4Certificate.HostChecks.Host13
import Erdos128.C4Certificate.HostChecks.Host14
import Erdos128.C4Certificate.HostChecks.Host15
import Erdos128.C4Certificate.HostChecks.Host16
import Erdos128.C4Certificate.HostChecks.Host17
import Erdos128.C4Certificate.HostChecks.Host18
import Erdos128.C4Certificate.HostChecks.Host19
import Erdos128.C4Certificate.HostChecks.Host20
import Erdos128.C4Certificate.HostChecks.Host21
import Erdos128.C4Certificate.HostChecks.Host22
import Erdos128.C4Certificate.HostChecks.Host23
import Erdos128.C4Certificate.HostChecks.Host24
import Erdos128.C4Certificate.HostChecks.Host25
import Erdos128.C4Certificate.HostChecks.Host26
import Erdos128.C4Certificate.HostChecks.Host27
import Erdos128.C4Certificate.HostChecks.Host28
import Erdos128.C4Certificate.HostChecks.Host29
import Erdos128.C4Certificate.HostChecks.Host30
import Erdos128.C4Certificate.HostChecks.Host31
import Erdos128.C4Certificate.HostChecks.Host32
import Erdos128.C4Certificate.HostChecks.Host33
import Erdos128.C4Certificate.HostChecks.Host34
import Erdos128.C4Certificate.HostChecks.Host35
import Erdos128.C4Certificate.HostChecks.Host36
import Erdos128.C4Certificate.HostChecks.Host37

namespace Erdos128.C4Certificate

def hostMasks : List Nat := [0, 16384, 16388, 96, 28, 20496, 6400, 16420, 24588, 10512, 4680, 8290, 60, 20528, 8266, 4776, 4649, 26896, 929, 12295, 9313, 4696, 21009, 24620, 1731, 126, 8302, 15426, 1752, 4905, 21041, 23202, 26850, 21045, 12857, 15768, 23217, 23221]

theorem certificate_of_mem_hostMasks {n : Nat} (h : n ∈ hostMasks) :
    sosCoefficient (maskOfNat n) ≤ targetCoefficient (maskOfNat n) := by
  simp only [hostMasks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certificate_host0
  · exact certificate_host1
  · exact certificate_host2
  · exact certificate_host3
  · exact certificate_host4
  · exact certificate_host5
  · exact certificate_host6
  · exact certificate_host7
  · exact certificate_host8
  · exact certificate_host9
  · exact certificate_host10
  · exact certificate_host11
  · exact certificate_host12
  · exact certificate_host13
  · exact certificate_host14
  · exact certificate_host15
  · exact certificate_host16
  · exact certificate_host17
  · exact certificate_host18
  · exact certificate_host19
  · exact certificate_host20
  · exact certificate_host21
  · exact certificate_host22
  · exact certificate_host23
  · exact certificate_host24
  · exact certificate_host25
  · exact certificate_host26
  · exact certificate_host27
  · exact certificate_host28
  · exact certificate_host29
  · exact certificate_host30
  · exact certificate_host31
  · exact certificate_host32
  · exact certificate_host33
  · exact certificate_host34
  · exact certificate_host35
  · exact certificate_host36
  · exact certificate_host37

end Erdos128.C4Certificate
