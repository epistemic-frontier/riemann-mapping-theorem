
${
  $( Shared derivation using rpmulcld, a1i, 2rp, elrpd, a1i. $)
  rmcs344 $p |- ( ph -> ( 2 x. ( 1 / 2 ) ) e. RR+ ) $=
    wph c2 c1 c2 cdiv co c2 crp wcel wph 2rp a1i wph c1 c2 cdiv co c1 c2 cdiv
      co cr wcel wph halfre a1i cc0 c1 c2 cdiv co clt wbr wph halfgt0 a1i
      elrpd rpmulcld $.
$}
${
  $d t W $.
  rmexremcl.1 $e |- ( ph -> W e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    -cn-> CC ) ) $.
  $( The four sides lie in the punctured unit disk, so the outer contour
    integral is complex. $)
  rmexremcl $p |- ( ph -> ( ( S. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. (
    1 / 2 ) ) ) ) ( W ` ( t + ( _i x. -u ( 1 / 2 ) ) ) ) _d t - S. ( -u ( 1 /
    2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ( W ` ( t + ( _i x. ( -u (
    1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ) ) _d t ) + ( _i x. ( S. ( -u ( 1 / 2 )
    [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ( W ` ( ( -u ( 1 / 2 ) + ( 2
    x. ( 1 / 2 ) ) ) + ( _i x. t ) ) ) _d t - S. ( -u ( 1 / 2 ) [,] ( -u ( 1 /
    2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ( W ` ( -u ( 1 / 2 ) + ( _i x. t ) ) ) _d t )
    ) ) e. CC ) $=
    wph vt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif c2 c1 c2 cdiv co cmul
      co cW c1 c2 cdiv co cneg c1 c2 cdiv co cneg wph c1 c2 cdiv co c1 c2 cdiv
      co cr wcel wph halfre a1i renegcld wph c1 c2 cdiv co c1 c2 cdiv co cr
      wcel wph halfre a1i renegcld wph rmcs344 rmexremcl.1 vt cv ci c1 c2 cdiv
      co cneg cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel vt c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wral wph vt rmrtinside1 a1i vt cv ci c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cmul co caddc co cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel vt c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2
      c1 c2 cdiv co cmul co caddc co cicc co wral wph vt rmrtinside2 a1i c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc co
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel vt c1 c2 cdiv co cneg
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wral wph vt
      rmrtinside3 a1i c1 c2 cdiv co cneg ci vt cv cmul co caddc co cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel vt c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wral wph vt
      rmrtinside4 a1i rmexcside $.
$}
