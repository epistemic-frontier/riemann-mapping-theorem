${
  rmscdstep.1 $e |- ( ph -> P e. CC ) $.
  rmscdstep.2 $e |- ( ph -> Z e. CC ) $.
  rmscdstep.3 $e |- ( ph -> T e. RR+ ) $.
  $( A step along the ray from the center has length equal to the scale times
    the original radius. $)
  rmscdstep $p |- ( ph -> ( abs ` ( ( ( T x. ( Z - P ) ) + Z ) - Z ) ) = ( T
    x. ( abs ` ( Z - P ) ) ) ) $=
    wph cT cZ cP cmin co cmul co cZ caddc co cZ cmin co cabs cfv cT cabs cfv
      cZ cP cmin co cabs cfv cmul co cT cZ cP cmin co cabs cfv cmul co wph cT
      cZ cP cmin co cmul co cZ caddc co cZ cmin co cabs cfv cT cZ cP cmin co
      cmul co cabs cfv cT cabs cfv cZ cP cmin co cabs cfv cmul co wph cT cZ cP
      cmin co cmul co cZ caddc co cZ cmin co cT cZ cP cmin co cmul co cabs wph
      cT cZ cP cmin co cmul co cZ wph cT cZ cP cmin co wph cT rmscdstep.3
      rpcnd wph cZ cP rmscdstep.2 rmscdstep.1 subcld mulcld rmscdstep.2 pncand
      fveq2d wph cT cZ cP cmin co wph cT rmscdstep.3 rpcnd wph cZ cP
      rmscdstep.2 rmscdstep.1 subcld absmuld eqtrd wph cT cabs cfv cT cZ cP
      cmin co cabs cfv cmul wph cT wph cT rmscdstep.3 rpred wph cT rmscdstep.3
      rpge0d absidd oveq1d eqtrd $.
$}

${
  rmscdextent.1 $e |- ( ph -> P e. CC ) $.
  rmscdextent.2 $e |- ( ph -> Z e. CC ) $.
  rmscdextent.3 $e |- ( ph -> T e. RR+ ) $.
  $( Exact radial distance of a point moved outwards on a ray. $)
  rmscdextent $p |- ( ph -> ( abs ` ( ( ( T x. ( Z - P ) ) + Z ) - P ) ) = ( (
    T + 1 ) x. ( abs ` ( Z - P ) ) ) ) $=
    wph cT cZ cP cmin co cmul co cZ caddc co cP cmin co cabs cfv cT c1 caddc
      co cabs cfv cZ cP cmin co cabs cfv cmul co cT c1 caddc co cZ cP cmin co
      cabs cfv cmul co wph cT cZ cP cmin co cmul co cZ caddc co cP cmin co
      cabs cfv cT c1 caddc co cZ cP cmin co cmul co cabs cfv cT c1 caddc co
      cabs cfv cZ cP cmin co cabs cfv cmul co wph cT cZ cP cmin co cmul co cZ
      caddc co cP cmin co cT c1 caddc co cZ cP cmin co cmul co cabs wph cT cZ
      cP cmin co cmul co cZ caddc co cP cmin co cT cZ cP cmin co cmul co cZ cP
      cmin co caddc co cT c1 caddc co cZ cP cmin co cmul co wph cT cZ cP cmin
      co cmul co cZ cP wph cT cZ cP cmin co wph cT rmscdextent.3 rpcnd wph cZ
      cP rmscdextent.2 rmscdextent.1 subcld mulcld rmscdextent.2 rmscdextent.1
      addsubassd wph cT cZ cP cmin co wph cT rmscdextent.3 rpcnd wph cZ cP
      rmscdextent.2 rmscdextent.1 subcld adddirp1d eqtr4d fveq2d wph cT c1
      caddc co cZ cP cmin co wph cT c1 caddc co wph cT c1 rmscdextent.3 c1 crp
      wcel wph 1rp a1i rpaddcld rpcnd wph cZ cP rmscdextent.2 rmscdextent.1
      subcld absmuld eqtrd wph cT c1 caddc co cabs cfv cT c1 caddc co cZ cP
      cmin co cabs cfv cmul wph cT c1 caddc co wph cT c1 caddc co wph cT c1
      rmscdextent.3 c1 crp wcel wph 1rp a1i rpaddcld rpred wph cT c1 caddc co
      wph cT c1 rmscdextent.3 c1 crp wcel wph 1rp a1i rpaddcld rpge0d absidd
      oveq1d eqtrd $.
$}

${
  rmscdaway.1 $e |- ( ph -> P e. CC ) $.
  rmscdaway.2 $e |- ( ph -> Z e. CC ) $.
  rmscdaway.3 $e |- ( ph -> R e. RR+ ) $.
  rmscdaway.4 $e |- ( ph -> T e. RR+ ) $.
  rmscdaway.5 $e |- ( ph -> ( abs ` ( Z - P ) ) = R ) $.
  $( A positive radial step from a circle is strictly outside the
    corresponding closed disk. $)
  rmscdaway $p |- ( ph -> R < ( abs ` ( ( ( T x. ( Z - P ) ) + Z ) - P ) ) )
    $=
    wph cR cT c1 caddc co cR cmul co cT cZ cP cmin co cmul co cZ caddc co cP
      cmin co cabs cfv clt wph c1 cR cmul co cR cT c1 caddc co cR cmul co clt
      wph cR wph cR rmscdaway.3 rpcnd mullidd wph c1 cT c1 caddc co clt wbr c1
      cR cmul co cT c1 caddc co cR cmul co clt wbr wph cc0 cT clt wbr c1 cT c1
      caddc co clt wbr wph cT rmscdaway.4 rpgt0d wph cT c1 wph cT rmscdaway.4
      rpred wph 1red ltaddpos2d mpbid wph c1 cT c1 caddc co cR wph 1red wph cT
      c1 wph cT rmscdaway.4 rpred wph 1red readdcld rmscdaway.3 ltmul1d mpbid
      eqbrtrrd wph cT cZ cP cmin co cmul co cZ caddc co cP cmin co cabs cfv cT
      c1 caddc co cZ cP cmin co cabs cfv cmul co cT c1 caddc co cR cmul co wph
      cP cT cZ rmscdaway.1 rmscdaway.2 rmscdaway.4 rmscdextent wph cZ cP cmin
      co cabs cfv cR cT c1 caddc co cmul rmscdaway.5 oveq2d eqtrd breqtrrd $.
$}

${
  rmscdnear.1 $e |- ( ph -> P e. CC ) $.
  rmscdnear.2 $e |- ( ph -> Z e. CC ) $.
  rmscdnear.3 $e |- ( ph -> R e. RR+ ) $.
  rmscdnear.4 $e |- ( ph -> E e. RR+ ) $.
  rmscdnear.5 $e |- ( ph -> ( abs ` ( Z - P ) ) = R ) $.
  $( The radial step of half the neighborhood radius stays inside that
    neighborhood. $)
  rmscdnear $p |- ( ph -> ( ( ( ( E / 2 ) / R ) x. ( Z - P ) ) + Z ) e. ( Z (
    ball ` ( abs o. - ) ) E ) ) $=
    wph cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co cZ cE cabs
      cmin ccom cbl cfv co wcel cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co
      cZ caddc co cZ cmin co cabs cfv cE clt wbr wph cE c2 cdiv co cR cdiv co
      cZ cP cmin co cmul co cZ caddc co cZ cmin co cabs cfv cE c2 cdiv co cE
      clt wph cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co cZ
      cmin co cabs cfv cE c2 cdiv co cR cdiv co cR cmul co cE c2 cdiv co wph
      cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co cZ cmin co
      cabs cfv cE c2 cdiv co cR cdiv co cZ cP cmin co cabs cfv cmul co cE c2
      cdiv co cR cdiv co cR cmul co wph cP cE c2 cdiv co cR cdiv co cZ
      rmscdnear.1 rmscdnear.2 wph cE c2 cdiv co cR wph cE rmscdnear.4
      rphalfcld rmscdnear.3 rpdivcld rmscdstep wph cZ cP cmin co cabs cfv cR
      cE c2 cdiv co cR cdiv co cmul rmscdnear.5 oveq2d eqtrd wph cE c2 cdiv co
      cR wph cE c2 cdiv co wph cE rmscdnear.4 rphalfcld rpcnd wph cR
      rmscdnear.3 rpcnd wph cR rmscdnear.3 rpne0d divcan1d eqtrd wph cE
      rmscdnear.4 rphalfltd eqbrtrd wph cZ cE cE c2 cdiv co cR cdiv co cZ cP
      cmin co cmul co cZ caddc co rmscdnear.2 rmscdnear.4 wph cE c2 cdiv co cR
      cdiv co cZ cP cmin co cmul co cZ wph cE c2 cdiv co cR cdiv co cZ cP cmin
      co wph cE c2 cdiv co cR cdiv co wph cE c2 cdiv co cR wph cE rmscdnear.4
      rphalfcld rmscdnear.3 rpdivcld rpcnd wph cZ cP rmscdnear.2 rmscdnear.1
      subcld mulcld rmscdnear.2 addcld rmscball mpbird $.
$}

${
  $d z Z $.
  $d z P $.
  $d z R $.
  rmsccbel.1 $e |- ( ph -> P e. CC ) $.
  rmsccbel.2 $e |- ( ph -> Z e. CC ) $.
  $( Closed disk membership in terms of the distance from the center. $)
  rmsccbel $p |- ( ph -> ( Z e. { z e. CC | ( P ( abs o. - ) z ) <_ R } <-> (
    abs ` ( Z - P ) ) <_ R ) ) $=
    wph cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wcel cP cZ cabs
      cmin ccom co cR cle wbr cZ cP cmin co cabs cfv cR cle wbr wph cZ cc wcel
      cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wcel cP cZ cabs cmin
      ccom co cR cle wbr wb rmsccbel.2 cP vz cv cabs cmin ccom co cR cle wbr
      cP cZ cabs cmin ccom co cR cle wbr vz cZ cc vz cv cZ wceq cP vz cv cabs
      cmin ccom co cP cZ cabs cmin ccom co cR cle vz cv cZ wceq vz cv cZ cP
      cabs cmin ccom vz cv cZ wceq id oveq2d breq1d elrab3 syl wph cP cZ cabs
      cmin ccom co cZ cP cmin co cabs cfv cR cle wph cP cZ cabs cmin ccom co
      cP cZ cmin co cabs cfv cZ cP cmin co cabs cfv wph cP cc wcel cZ cc wcel
      cP cZ cabs cmin ccom co cP cZ cmin co cabs cfv wceq rmsccbel.1
      rmsccbel.2 cP cZ cabs cmin ccom cabs cmin ccom eqid cnmetdval syl2anc
      wph cP cc wcel cZ cc wcel cP cZ cmin co cabs cfv cZ cP cmin co cabs cfv
      wceq rmsccbel.1 rmsccbel.2 cP cZ abssub syl2anc eqtrd breq1d bitrd $.
$}

${
  $d z Z $.
  $d z P $.
  $d z R $.
  $d z E $.
  rmsccbtouch.1 $e |- ( ph -> P e. CC ) $.
  rmsccbtouch.2 $e |- ( ph -> Z e. CC ) $.
  rmsccbtouch.3 $e |- ( ph -> R e. RR+ ) $.
  rmsccbtouch.4 $e |- ( ph -> E e. RR+ ) $.
  rmsccbtouch.5 $e |- ( ph -> ( abs ` ( Z - P ) ) = R ) $.
  $( No open ball centered on the circle is contained in the closed disk. $)
  rmsccbtouch $p |- ( ph -> -. ( Z ( ball ` ( abs o. - ) ) E ) C_ { z e. CC |
    ( P ( abs o. - ) z ) <_ R } ) $=
    wph cZ cE cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab wss cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc
      co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wcel wph cE c2 cdiv
      co cR cdiv co cZ cP cmin co cmul co cZ caddc co cP vz cv cabs cmin ccom
      co cR cle wbr vz cc crab wcel cE c2 cdiv co cR cdiv co cZ cP cmin co
      cmul co cZ caddc co cP cmin co cabs cfv cR cle wbr wph cR cE c2 cdiv co
      cR cdiv co cZ cP cmin co cmul co cZ caddc co cP cmin co cabs cfv clt wbr
      cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co cP cmin co
      cabs cfv cR cle wbr wn wph cP cR cE c2 cdiv co cR cdiv co cZ
      rmsccbtouch.1 rmsccbtouch.2 rmsccbtouch.3 wph cE c2 cdiv co cR wph cE
      rmsccbtouch.4 rphalfcld rmsccbtouch.3 rpdivcld rmsccbtouch.5 rmscdaway
      wph cR cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co cP
      cmin co cabs cfv wph cR rmsccbtouch.3 rpred wph cE c2 cdiv co cR cdiv co
      cZ cP cmin co cmul co cZ caddc co cP cmin co wph cE c2 cdiv co cR cdiv
      co cZ cP cmin co cmul co cZ caddc co cP wph cE c2 cdiv co cR cdiv co cZ
      cP cmin co cmul co cZ wph cE c2 cdiv co cR cdiv co cZ cP cmin co wph cE
      c2 cdiv co cR cdiv co wph cE c2 cdiv co cR wph cE rmsccbtouch.4
      rphalfcld rmsccbtouch.3 rpdivcld rpcnd wph cZ cP rmsccbtouch.2
      rmsccbtouch.1 subcld mulcld rmsccbtouch.2 addcld rmsccbtouch.1 subcld
      abscld ltnled mpbid wph vz cP cR cE c2 cdiv co cR cdiv co cZ cP cmin co
      cmul co cZ caddc co rmsccbtouch.1 wph cE c2 cdiv co cR cdiv co cZ cP
      cmin co cmul co cZ wph cE c2 cdiv co cR cdiv co cZ cP cmin co wph cE c2
      cdiv co cR cdiv co wph cE c2 cdiv co cR wph cE rmsccbtouch.4 rphalfcld
      rmsccbtouch.3 rpdivcld rpcnd wph cZ cP rmsccbtouch.2 rmsccbtouch.1
      subcld mulcld rmsccbtouch.2 addcld rmsccbel mtbird wph cZ cE cabs cmin
      ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wss wa
      cZ cE cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz
      cc crab cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ caddc co wph
      cZ cE cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz
      cc crab wss simpr wph cE c2 cdiv co cR cdiv co cZ cP cmin co cmul co cZ
      caddc co cZ cE cabs cmin ccom cbl cfv co wcel cZ cE cabs cmin ccom cbl
      cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wss wph cP cR cE
      cZ rmsccbtouch.1 rmsccbtouch.2 rmsccbtouch.3 rmsccbtouch.4 rmsccbtouch.5
      rmscdnear adantr sseldd mtand $.
$}

${
  $d z Z $.
  $d z P $.
  $d z R $.
  $d z E $.
  rmsccbwithin.1 $e |- ( ph -> P e. CC ) $.
  rmsccbwithin.2 $e |- ( ph -> Z e. CC ) $.
  rmsccbwithin.3 $e |- ( ph -> R e. RR+ ) $.
  rmsccbwithin.4 $e |- ( ph -> E e. RR+ ) $.
  rmsccbwithin.5 $e |- ( ph -> ( Z ( ball ` ( abs o. - ) ) E ) C_ { z e. CC |
    ( P ( abs o. - ) z ) <_ R } ) $.
  $( If a positive-radius neighborhood fits in a closed disk then its center
    satisfies the strict radius inequality. $)
  rmsccbwithin $p |- ( ph -> ( abs ` ( Z - P ) ) < R ) $=
    wph cZ cP cmin co cabs cfv cR wph cZ cP cmin co wph cZ cP rmsccbwithin.2
      rmsccbwithin.1 subcld abscld wph cR rmsccbwithin.3 rpred wph cR cZ cP
      cmin co cabs cfv cle wbr cZ cE cabs cmin ccom cbl cfv co cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab wss wph cZ cE cabs cmin ccom cbl cfv
      co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wss cR cZ cP cmin co
      cabs cfv cle wbr rmsccbwithin.5 adantr wph cR cZ cP cmin co cabs cfv cle
      wbr wa vz cP cR cE cZ wph cP cc wcel cR cZ cP cmin co cabs cfv cle wbr
      rmsccbwithin.1 adantr wph cZ cc wcel cR cZ cP cmin co cabs cfv cle wbr
      rmsccbwithin.2 adantr wph cR crp wcel cR cZ cP cmin co cabs cfv cle wbr
      rmsccbwithin.3 adantr wph cE crp wcel cR cZ cP cmin co cabs cfv cle wbr
      rmsccbwithin.4 adantr wph cR cZ cP cmin co cabs cfv cle wbr wa cZ cP
      cmin co cabs cfv cR wceq cZ cP cmin co cabs cfv cR cle wbr cR cZ cP cmin
      co cabs cfv cle wbr wa wph cR cZ cP cmin co cabs cfv cle wbr wa cZ cP
      cmin co cabs cfv cR cle wbr cR cZ cP cmin co cabs cfv cle wbr wph cZ cP
      cmin co cabs cfv cR cle wbr cR cZ cP cmin co cabs cfv cle wbr wph cZ cP
      vz cv cabs cmin ccom co cR cle wbr vz cc crab wcel cZ cP cmin co cabs
      cfv cR cle wbr wph cZ cE cabs cmin ccom cbl cfv co cP vz cv cabs cmin
      ccom co cR cle wbr vz cc crab cZ rmsccbwithin.5 wph cZ cZ cE cabs cmin
      ccom cbl cfv co wcel cZ cZ cmin co cabs cfv cE clt wbr wph cZ cZ cmin co
      cabs cfv cc0 cE clt wph cZ cZ cmin co cabs cfv cc0 cabs cfv cc0 wph cZ
      cZ cmin co cc0 cabs wph cZ rmsccbwithin.2 subidd fveq2d cc0 cabs cfv cc0
      wceq wph abs0 a1i eqtrd wph cE rmsccbwithin.4 rpgt0d eqbrtrd wph cZ cE
      cZ rmsccbwithin.2 rmsccbwithin.4 rmsccbwithin.2 rmscball mpbird sseldd
      wph vz cP cR cZ rmsccbwithin.1 rmsccbwithin.2 rmsccbel mpbid adantr wph
      cR cZ cP cmin co cabs cfv cle wbr simpr jca wph cR cZ cP cmin co cabs
      cfv cle wbr wa cZ cP cmin co cabs cfv cR wph cR cZ cP cmin co cabs cfv
      cle wbr wa cZ cP cmin co wph cR cZ cP cmin co cabs cfv cle wbr wa cZ cP
      wph cZ cc wcel cR cZ cP cmin co cabs cfv cle wbr rmsccbwithin.2 adantr
      wph cP cc wcel cR cZ cP cmin co cabs cfv cle wbr rmsccbwithin.1 adantr
      subcld abscld wph cR cZ cP cmin co cabs cfv cle wbr wa cR wph cR crp
      wcel cR cZ cP cmin co cabs cfv cle wbr rmsccbwithin.3 adantr rpred
      letri3d mpbird rmsccbtouch pm2.65da nleltd $.
$}

${
  $d z Z $.
  $d z P $.
  $d z R $.
  $d x z $.
  $d x P $.
  $d x R $.
  $d x Z $.
  $d x ph $.
  rmsccbstrict.1 $e |- ( ph -> P e. CC ) $.
  rmsccbstrict.2 $e |- ( ph -> Z e. CC ) $.
  rmsccbstrict.3 $e |- ( ph -> R e. RR+ ) $.
  rmsccbstrict.4 $e |- ( ph -> Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` { z e.
    CC | ( P ( abs o. - ) z ) <_ R } ) ) $.
  $( Interior points of the closed disk are strictly closer to its center than
    the radius. $)
  rmsccbstrict $p |- ( ph -> ( abs ` ( Z - P ) ) < R ) $=
    wph cZ vx cv cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle
      wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wss vx crp wrex cZ cP cmin
      co cabs cfv cR clt wbr wph cabs cmin ccom cc cxmet cfv wcel cP vz cv
      cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv
      ccnfld ctopn cfv wcel cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv wcel cZ vx cv cabs cmin ccom cbl cfv
      co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt
      cfv cfv wss vx crp wrex cabs cmin ccom cc cxmet cfv wcel wph cnxmet a1i
      wph ccnfld ctopn cfv ctop wcel cP vz cv cabs cmin ccom co cR cle wbr vz
      cc crab cc wss cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld
      ctopn cfv cnt cfv cfv ccnfld ctopn cfv wcel ccnfld ctopn cfv ctop wcel
      wph ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop a1i cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab cc wss wph cP vz cv cabs cmin ccom co
      cR cle wbr vz cc ssrab2 a1i cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cc unicntop ntropn syl2anc rmsccbstrict.4 vx cP vz
      cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv
      cabs cmin ccom cZ ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtopn mopni2 syl3anc wph cZ vx cv cabs cmin ccom cbl cfv co cP
      vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv
      cfv wss cZ cP cmin co cabs cfv cR clt wbr vx crp wph vx cv crp wcel wa
      cZ vx cv cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab ccnfld ctopn cfv cnt cfv cfv wss cZ cP cmin co cabs cfv cR
      clt wbr wph vx cv crp wcel wa cZ vx cv cabs cmin ccom cbl cfv co cP vz
      cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv
      wss wa vz cP cR vx cv cZ wph vx cv crp wcel wa cP cc wcel cZ vx cv cabs
      cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab
      ccnfld ctopn cfv cnt cfv cfv wss wph cP cc wcel vx cv crp wcel
      rmsccbstrict.1 adantr adantr wph vx cv crp wcel wa cZ cc wcel cZ vx cv
      cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv wss wph cZ cc wcel vx cv crp wcel
      rmsccbstrict.2 adantr adantr wph vx cv crp wcel wa cR crp wcel cZ vx cv
      cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv wss wph cR crp wcel vx cv crp wcel
      rmsccbstrict.3 adantr adantr wph vx cv crp wcel wa vx cv crp wcel cZ vx
      cv cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv wss wph vx cv crp wcel simpr adantr
      wph vx cv crp wcel wa cZ vx cv cabs cmin ccom cbl cfv co cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wss wa
      cZ vx cv cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab ccnfld ctopn cfv cnt cfv cfv cP vz cv cabs cmin ccom co cR
      cle wbr vz cc crab wph vx cv crp wcel wa cZ vx cv cabs cmin ccom cbl cfv
      co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt
      cfv cfv wss simpr wph vx cv crp wcel wa cP vz cv cabs cmin ccom co cR
      cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv cP vz cv cabs cmin ccom
      co cR cle wbr vz cc crab wss cZ vx cv cabs cmin ccom cbl cfv co cP vz cv
      cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wss
      wph cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv
      cnt cfv cfv cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wss vx cv
      crp wcel wph ccnfld ctopn cfv ctop wcel cP vz cv cabs cmin ccom co cR
      cle wbr vz cc crab cc wss cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab wss ccnfld ctopn cfv ctop wcel wph ccnfld ctopn cfv ccnfld
      ctopn cfv eqid cnfldtop a1i cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab cc wss wph cP vz cv cabs cmin ccom co cR cle wbr vz cc ssrab2 a1i
      cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cc
      unicntop ntrss2 syl2anc adantr adantr sstrd rmsccbwithin ex rexlimdva
      mpd $.
$}

${
  $d z P $.
  $d z R $.
  $d x z $.
  $d x P $.
  $d x R $.
  $d x ph $.
  rmsccbopen.1 $e |- ( ph -> P e. CC ) $.
  rmsccbopen.2 $e |- ( ph -> R e. RR+ ) $.
  $( The open disk is contained in the interior of the closed disk. $)
  rmsccbopen $p |- ( ph -> ( P ( ball ` ( abs o. - ) ) R ) C_ ( ( int ` (
    TopOpen ` CCfld ) ) ` { z e. CC | ( P ( abs o. - ) z ) <_ R } ) ) $=
    wph cP cR cabs cmin ccom cbl cfv co cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab cP vz cv cabs cmin ccom co cR cle wbr vz cc crab cc wss wph
      cP vz cv cabs cmin ccom co cR cle wbr vz cc ssrab2 a1i wph cP cR
      rmsccbopen.1 rmsccbopen.2 rmscballop wph vx cP cR cabs cmin ccom cbl cfv
      co cP vz cv cabs cmin ccom co cR cle wbr vz cc crab wph vx cv cP cR cabs
      cmin ccom cbl cfv co wcel wa vx cv cP vz cv cabs cmin ccom co cR cle wbr
      vz cc crab wcel vx cv cP cmin co cabs cfv cR cle wbr wph vx cv cP cR
      cabs cmin ccom cbl cfv co wcel wa vx cv cP cmin co cabs cfv cR wph vx cv
      cP cR cabs cmin ccom cbl cfv co wcel wa vx cv cP cmin co wph vx cv cP cR
      cabs cmin ccom cbl cfv co wcel wa vx cv cP wph cP cR cabs cmin ccom cbl
      cfv co cc vx cv wph cP cR rmsccbopen.1 rmsccbopen.2 rmscballss sselda
      wph cP cc wcel vx cv cP cR cabs cmin ccom cbl cfv co wcel rmsccbopen.1
      adantr subcld abscld wph vx cv cP cR cabs cmin ccom cbl cfv co wcel wa
      cR wph cR crp wcel vx cv cP cR cabs cmin ccom cbl cfv co wcel
      rmsccbopen.2 adantr rpred wph vx cv cP cR cabs cmin ccom cbl cfv co wcel
      wa vx cv cP cR cabs cmin ccom cbl cfv co wcel vx cv cP cmin co cabs cfv
      cR clt wbr wph vx cv cP cR cabs cmin ccom cbl cfv co wcel simpr wph vx
      cv cP cR cabs cmin ccom cbl cfv co wcel wa cP cR vx cv wph cP cc wcel vx
      cv cP cR cabs cmin ccom cbl cfv co wcel rmsccbopen.1 adantr wph cR crp
      wcel vx cv cP cR cabs cmin ccom cbl cfv co wcel rmsccbopen.2 adantr wph
      cP cR cabs cmin ccom cbl cfv co cc vx cv wph cP cR rmsccbopen.1
      rmsccbopen.2 rmscballss sselda rmscball mpbid ltled wph vx cv cP cR cabs
      cmin ccom cbl cfv co wcel wa vz cP cR vx cv wph cP cc wcel vx cv cP cR
      cabs cmin ccom cbl cfv co wcel rmsccbopen.1 adantr wph cP cR cabs cmin
      ccom cbl cfv co cc vx cv wph cP cR rmsccbopen.1 rmsccbopen.2 rmscballss
      sselda rmsccbel mpbird ssd rmscssint $.
$}

${
  $d z Z $.
  $d z P $.
  $d z R $.
  rmsccbint.1 $e |- ( ph -> P e. CC ) $.
  rmsccbint.2 $e |- ( ph -> Z e. CC ) $.
  rmsccbint.3 $e |- ( ph -> R e. RR+ ) $.
  $( Exact interior of a closed complex disk of positive radius. $)
  rmsccbint $p |- ( ph -> ( Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` { z e. CC |
    ( P ( abs o. - ) z ) <_ R } ) <-> ( abs ` ( Z - P ) ) < R ) ) $=
    wph cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv
      cnt cfv cfv wcel cZ cP cmin co cabs cfv cR clt wbr wph cZ cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel wa
      vz cP cR cZ wph cP cc wcel cZ cP vz cv cabs cmin ccom co cR cle wbr vz
      cc crab ccnfld ctopn cfv cnt cfv cfv wcel rmsccbint.1 adantr wph cZ cc
      wcel cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc crab ccnfld ctopn
      cfv cnt cfv cfv wcel rmsccbint.2 adantr wph cR crp wcel cZ cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel
      rmsccbint.3 adantr wph cZ cP vz cv cabs cmin ccom co cR cle wbr vz cc
      crab ccnfld ctopn cfv cnt cfv cfv wcel simpr rmsccbstrict wph cZ cP cmin
      co cabs cfv cR clt wbr wa cP cR cabs cmin ccom cbl cfv co cP vz cv cabs
      cmin ccom co cR cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv cZ wph
      cZ cP cmin co cabs cfv cR clt wbr wa vz cP cR wph cP cc wcel cZ cP cmin
      co cabs cfv cR clt wbr rmsccbint.1 adantr wph cR crp wcel cZ cP cmin co
      cabs cfv cR clt wbr rmsccbint.3 adantr rmsccbopen wph cZ cP cmin co cabs
      cfv cR clt wbr wa cZ cP cR cabs cmin ccom cbl cfv co wcel cZ cP cmin co
      cabs cfv cR clt wbr wph cZ cP cmin co cabs cfv cR clt wbr simpr wph cZ
      cP cmin co cabs cfv cR clt wbr wa cP cR cZ wph cP cc wcel cZ cP cmin co
      cabs cfv cR clt wbr rmsccbint.1 adantr wph cR crp wcel cZ cP cmin co
      cabs cfv cR clt wbr rmsccbint.3 adantr wph cZ cc wcel cZ cP cmin co cabs
      cfv cR clt wbr rmsccbint.2 adantr rmscball mpbird sseldd impbida $.
$}

${
  $d z Z $.
  $d z U $.
  $d z L $.
  rmschint.1 $e |- ( ph -> Z e. CC ) $.
  rmschint.2 $e |- ( ph -> U e. CC ) $.
  rmschint.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschint.4 $e |- ( ph -> L e. RR ) $.
  rmschint.5 $e |- ( ph -> 1 < L ) $.
  rmschint.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( Strict passage of one reading is equivalent to membership in the interior
    of its horodisk. $)
  rmschint $p |- ( ph -> ( Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` { z e. CC |
    ( ( U / ( L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) <-> ( ( (
    abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) < L ) ) $=
    wph cZ cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel cU cL c1
      caddc co cdiv co cZ cmin co cabs cfv cL cL c1 caddc co cdiv co clt wbr
      cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL clt wbr wph cZ cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn cfv cnt cfv
      cfv wcel cZ cU cL c1 caddc co cdiv co cmin co cabs cfv cL cL c1 caddc co
      cdiv co clt wbr cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1
      caddc co cdiv co clt wbr wph vz cU cL c1 caddc co cdiv co cL cL c1 caddc
      co cdiv co cZ wph cU cL c1 caddc co rmschint.2 wph cL c1 caddc co wph cL
      rmschint.4 rmschint.5 rmscladd rpcnd wph cL c1 caddc co wph cL
      rmschint.4 rmschint.5 rmscladd rpne0d divcld rmschint.1 wph cL cL c1
      caddc co wph cL rmschint.4 wph cc0 c1 cL wph 0red wph 1red rmschint.4
      cc0 c1 clt wbr wph 0lt1 a1i rmschint.5 lttrd elrpd wph cL rmschint.4
      rmschint.5 rmscladd rpdivcld rmsccbint wph cZ cU cL c1 caddc co cdiv co
      cmin co cabs cfv cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1
      caddc co cdiv co clt wph cZ cc wcel cU cL c1 caddc co cdiv co cc wcel cZ
      cU cL c1 caddc co cdiv co cmin co cabs cfv cU cL c1 caddc co cdiv co cZ
      cmin co cabs cfv wceq rmschint.1 wph cU cL c1 caddc co rmschint.2 wph cL
      c1 caddc co wph cL rmschint.4 rmschint.5 rmscladd rpcnd wph cL c1 caddc
      co wph cL rmschint.4 rmschint.5 rmscladd rpne0d divcld cZ cU cL c1 caddc
      co cdiv co abssub syl2anc breq1d bitrd wph cU cL cZ rmschint.1
      rmschint.2 rmschint.3 rmschint.4 rmschint.5 rmschint.6 rmschreadlt
      bitr4d $.
$}

${
  rmscntrin.1 $e |- ( ph -> A C_ CC ) $.
  rmscntrin.2 $e |- ( ph -> B C_ CC ) $.
  $( The interior of a finite intersection is the intersection of the
    interiors. $)
  rmscntrin $p |- ( ph -> ( Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` ( A i^i B )
    ) <-> ( Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` A ) /\ Z e. ( ( int ` (
    TopOpen ` CCfld ) ) ` B ) ) ) ) $=
    wph cZ cA cB cin ccnfld ctopn cfv cnt cfv cfv wcel cZ cA ccnfld ctopn cfv
      cnt cfv cfv cB ccnfld ctopn cfv cnt cfv cfv cin wcel cZ cA ccnfld ctopn
      cfv cnt cfv cfv wcel cZ cB ccnfld ctopn cfv cnt cfv cfv wcel wa wph cA
      cB cin ccnfld ctopn cfv cnt cfv cfv cA ccnfld ctopn cfv cnt cfv cfv cB
      ccnfld ctopn cfv cnt cfv cfv cin cZ wph ccnfld ctopn cfv ctop wcel cA cc
      wss cB cc wss cA cB cin ccnfld ctopn cfv cnt cfv cfv cA ccnfld ctopn cfv
      cnt cfv cfv cB ccnfld ctopn cfv cnt cfv cfv cin wceq ccnfld ctopn cfv
      ctop wcel wph ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop a1i
      rmscntrin.1 rmscntrin.2 cA cB ccnfld ctopn cfv cc unicntop ntrin syl3anc
      eleq2d cZ cA ccnfld ctopn cfv cnt cfv cfv cB ccnfld ctopn cfv cnt cfv
      cfv elin bitrdi $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckints.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckints.2 $e |- ( ph -> L e. RR ) $.
  rmsckints.3 $e |- ( ph -> 1 < L ) $.
  rmsckints.4 $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( A point in the unit disk is interior to the layer precisely when all four
    readings pass strictly. $)
  rmsckints $p |- ( ph -> ( Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` X ) <-> ( (
    ( ( ( abs ` ( 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) < L /\ ( ( (
    abs ` ( -u 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) < L ) /\ ( ( (
    ( abs ` ( _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) < L /\ ( ( (
    abs ` ( -u _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) < L ) ) ) ) $=
    wph cZ cX ccnfld ctopn cfv cnt cfv cfv wcel cZ c1 cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin ccnfld ctopn cfv cnt cfv cfv wcel cZ ci
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ccnfld ctopn cfv cnt
      cfv cfv wcel wa c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL clt wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wa ci cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr ci
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL clt wbr wa wa wph cZ cX ccnfld ctopn cfv cnt cfv cfv wcel cZ
      c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab cin cin ccnfld ctopn cfv cnt cfv cfv
      wcel cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc
      co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ccnfld
      ctopn cfv cnt cfv cfv wcel cZ ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin ccnfld ctopn cfv cnt cfv cfv wcel wa wph cX ccnfld ctopn cfv
      cnt cfv cfv c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL
      c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin cin ccnfld ctopn cfv
      cnt cfv cfv cZ wph cX c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      cin ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin cin ccnfld
      ctopn cfv cnt cfv rmsckints.1 fveq2d eleq2d wph c1 cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin cZ wph c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab cc c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab inss1 c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab cc wss wph c1 cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc ssrab2
      a1i sstrid wph ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab cc ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      inss1 ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc
      co cdiv co cle wbr vz cc crab cc wss wph ci cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc ssrab2 a1i
      sstrid rmscntrin bitrd wph cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin ccnfld ctopn cfv cnt cfv cfv wcel c1 cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr wa cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      ccnfld ctopn cfv cnt cfv cfv wcel ci cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr
      wa wph cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      ccnfld ctopn cfv cnt cfv cfv wcel cZ c1 cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld
      ctopn cfv cnt cfv cfv wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn
      cfv cnt cfv cfv wcel wa c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL clt wbr c1 cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wa wph c1
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cZ c1 cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab cc wss wph c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc ssrab2 a1i c1 cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      cc wss wph c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc ssrab2 a1i rmscntrin wph cZ c1 cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel c1 cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr cZ c1
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr wph vz c1 cL cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmsckints.4 cZ rmdkbel sylib simpld wph 1cnd c1 cabs cfv c1 wceq wph
      abs1 a1i rmsckints.2 rmsckints.3 wph cZ cc wcel cZ cabs cfv c1 clt wbr
      wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1
      clt wbr wa rmsckints.4 cZ rmdkbel sylib simprd rmschint wph vz c1 cneg
      cL cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckints.4 cZ
      rmdkbel sylib simpld wph c1 wph 1cnd negcld wph c1 cneg cabs cfv c1 cabs
      cfv c1 wph c1 wph 1cnd absnegd c1 cabs cfv c1 wceq wph abs1 a1i eqtrd
      rmsckints.2 rmsckints.3 wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmsckints.4 cZ rmdkbel sylib simprd rmschint anbi12d bitrd wph cZ ci cL
      c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ccnfld ctopn cfv cnt
      cfv cfv wcel cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel
      cZ ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc
      co cdiv co cle wbr vz cc crab ccnfld ctopn cfv cnt cfv cfv wcel wa ci cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL clt wbr wa wph ci cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab cc wss wph ci cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      ssrab2 a1i ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab cc wss wph ci cneg cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      ssrab2 a1i rmscntrin wph cZ ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn cfv
      cnt cfv cfv wcel ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL clt wbr cZ ci cneg cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld
      ctopn cfv cnt cfv cfv wcel ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wph vz ci cL cZ wph cZ cc
      wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckints.4 cZ rmdkbel sylib simpld
      ci cc wcel wph ax-icn a1i ci cabs cfv c1 wceq wph absi a1i rmsckints.2
      rmsckints.3 wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs
      cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmsckints.4 cZ rmdkbel sylib simprd rmschint wph vz ci cneg cL cZ wph cZ
      cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co
      wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckints.4 cZ rmdkbel sylib
      simpld wph ci ci cc wcel wph ax-icn a1i negcld wph ci cneg cabs cfv ci
      cabs cfv c1 wph ci ci cc wcel wph ax-icn a1i absnegd ci cabs cfv c1 wceq
      wph absi a1i eqtrd rmsckints.2 rmsckints.3 wph cZ cc wcel cZ cabs cfv c1
      clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs
      cfv c1 clt wbr wa rmsckints.4 cZ rmdkbel sylib simprd rmschint anbi12d
      bitrd anbi12d bitrd $.
$}

${
  rmsceqle.1 $e |- ( ph -> A e. RR ) $.
  rmsceqle.2 $e |- ( ph -> B e. RR ) $.
  rmsceqle.3 $e |- ( ph -> A <_ B ) $.
  $( Under the weak upper bound, failure of strict inequality means equality.
    $)
  rmsceqle $p |- ( ph -> ( -. A < B <-> A = B ) ) $=
    wph cA cB wceq cA cB clt wbr wn wph cA cB wceq cB cA cle wbr cA cB clt wbr
      wn wph cA cB wceq cA cB cle wbr cB cA cle wbr rmsceqle.3 wph cA cB
      rmsceqle.1 rmsceqle.2 letri3d mpbirand wph cB cA rmsceqle.2 rmsceqle.1
      lenltd bitrd bicomd $.
$}

${
  rmscnpair.1 $e |- ( ph -> ( -. ps <-> th ) ) $.
  rmscnpair.2 $e |- ( ph -> ( -. ch <-> ta ) ) $.
  $( If two tests cannot both pass strictly then one of the corresponding
    constraints is active, and conversely. $)
  rmscnpair $p |- ( ph -> ( -. ( ps /\ ch ) <-> ( th \/ ta ) ) ) $=
    wps wch wa wn wps wn wch wn wo wph wth wta wo wps wch ianor wph wps wn wth
      wch wn wta rmscnpair.1 rmscnpair.2 orbi12d bitrid $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckactive.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckactive.2 $e |- ( ph -> L e. RR ) $.
  rmsckactive.3 $e |- ( ph -> 1 < L ) $.
  rmsckactive.4 $e |- ( ph -> Z e. X ) $.
  $( At a point of the scan layer, being outside the interior is equivalent to
    some reading reaching the level. $)
  rmsckactive $p |- ( ph -> ( -. Z e. ( ( int ` ( TopOpen ` CCfld ) ) ` X )
    <-> ( ( ( ( ( abs ` ( 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) = L
    \/ ( ( ( abs ` ( -u 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) = L )
    \/ ( ( ( ( abs ` ( _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) = L \/
    ( ( ( abs ` ( -u _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) = L ) )
    ) ) $=
    wph cZ cX ccnfld ctopn cfv cnt cfv cfv wcel wn c1 cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL clt wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wa wa wn c1 cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL wceq wo ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL wceq ci cneg cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq wo wo wph cZ cX ccnfld
      ctopn cfv cnt cfv cfv wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL clt wbr c1 cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wa ci cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL clt wbr wa wa wph vz cL cX cZ rmsckactive.1
      rmsckactive.2 rmsckactive.3 wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld rmsckints notbid wph c1 cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr
      c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL clt wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL clt wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wa c1 cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      wceq c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL wceq wo ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL wceq ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq wo wph c1 cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL clt wbr c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL wceq c1 cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq wph c1 cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wph
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co wph
      c1 cZ cmin co cabs cfv wph c1 cZ cmin co wph c1 cZ wph 1cnd wph cZ cc
      wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl
      cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simpld subcld abscld
      resqcld wph cZ cabs cfv wph cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simpld cZ rmdkbel sylib simpld abscld wph cZ wph cZ cc
      wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl
      cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simpld absge0d wph
      cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin
      ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1
      rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simprd
      rmscden rerpdivcld rmsckactive.2 wph c1 cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wph c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simprd simpld simpld rmsceqle wph c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wph c1 cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co wph c1
      cneg cZ cmin co cabs cfv wph c1 cneg cZ cmin co wph c1 cneg cZ wph c1
      wph 1cnd negcld wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs
      cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ
      cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckactive.4 wph vz cL cX
      cZ rmsckactive.1 rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ
      rmdkbel sylib simpld subcld abscld resqcld wph cZ cabs cfv wph cZ wph cZ
      cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co
      wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1
      rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simpld
      abscld wph cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs
      cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ
      cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckactive.4 wph vz cL cX
      cZ rmsckactive.1 rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ
      rmdkbel sylib simpld absge0d wph cZ cc wcel cZ cabs cfv c1 clt wbr wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simpld cZ rmdkbel sylib simprd rmscden rerpdivcld
      rmsckactive.2 wph c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph c1 cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel cZ
      cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckactive.4 wph vz cL
      cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3 rmsckel mpbid simprd
      simpld simprd rmsceqle rmscnpair wph ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL clt wbr
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL wceq ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL wceq wph ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL wph ci cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co wph ci cZ cmin co cabs cfv wph
      ci cZ cmin co wph ci cZ ci cc wcel wph ax-icn a1i wph cZ cc wcel cZ cabs
      cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel
      cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simpld subcld abscld
      resqcld wph cZ cabs cfv wph cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simpld cZ rmdkbel sylib simpld abscld wph cZ wph cZ cc
      wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl
      cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simpld absge0d wph
      cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin
      ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1
      rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simprd
      rmscden rerpdivcld rmsckactive.2 wph ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wph c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simprd simprd simpld rmsceqle wph ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wph ci cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co wph ci
      cneg cZ cmin co cabs cfv wph ci cneg cZ cmin co wph ci cneg cZ wph ci ci
      cc wcel wph ax-icn a1i negcld wph cZ cc wcel cZ cabs cfv c1 clt wbr wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt
      wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simpld cZ rmdkbel sylib simpld subcld abscld resqcld wph
      cZ cabs cfv wph cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckactive.4 wph vz cL cX
      cZ rmsckactive.1 rmsckactive.2 rmsckactive.3 rmsckel mpbid simpld cZ
      rmdkbel sylib simpld abscld wph cZ wph cZ cc wcel cZ cabs cfv c1 clt wbr
      wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1
      clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3
      rmsckel mpbid simpld cZ rmdkbel sylib simpld absge0d wph cZ cc wcel cZ
      cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc
      wcel cZ cabs cfv c1 clt wbr wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co
      wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr wa wa wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wa wa rmsckactive.4 wph vz cL cX cZ rmsckactive.1 rmsckactive.2
      rmsckactive.3 rmsckel mpbid simpld cZ rmdkbel sylib simprd rmscden
      rerpdivcld rmsckactive.2 wph ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin
      co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle
      wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckactive.4 wph vz
      cL cX cZ rmsckactive.1 rmsckactive.2 rmsckactive.3 rmsckel mpbid simprd
      simprd simprd rmsceqle rmscnpair rmscnpair bitrd $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckboundary.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckboundary.2 $e |- ( ph -> L e. RR ) $.
  rmsckboundary.3 $e |- ( ph -> 1 < L ) $.
  $( A boundary point is precisely a point of the layer at which at least one
    of its four Cayley readings equals the level. $)
  rmsckboundary $p |- ( ph -> ( Z e. ( X \ ( ( int ` ( TopOpen ` CCfld ) ) ` X
    ) ) <-> ( Z e. X /\ ( ( ( ( ( abs ` ( 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z
    ) ^ 2 ) ) ) = L \/ ( ( ( abs ` ( -u 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z )
    ^ 2 ) ) ) = L ) \/ ( ( ( ( abs ` ( _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z )
    ^ 2 ) ) ) = L \/ ( ( ( abs ` ( -u _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^
    2 ) ) ) = L ) ) ) ) ) $=
    cZ cX cX ccnfld ctopn cfv cnt cfv cfv cdif wcel cZ cX wcel cZ cX ccnfld
      ctopn cfv cnt cfv cfv wcel wn wa wph cZ cX wcel c1 cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      wceq wo ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL wceq ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL wceq wo wo wa cZ cX cX ccnfld ctopn cfv
      cnt cfv cfv eldif wph cZ cX wcel cZ cX ccnfld ctopn cfv cnt cfv cfv wcel
      wn c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL wceq c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL wceq wo ci cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL wceq wo wo
      wph cZ cX wcel wa vz cL cX cZ wph cX c1 cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      cin cin wceq cZ cX wcel rmsckboundary.1 adantr wph cL cr wcel cZ cX wcel
      rmsckboundary.2 adantr wph c1 cL clt wbr cZ cX wcel rmsckboundary.3
      adantr wph cZ cX wcel simpr rmsckactive pm5.32da bitrid $.
$}
