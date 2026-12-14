${
  $d z R $.
  $d z S $.
  rmrtsqmono.1 $e |- ( ph -> S e. RR+ ) $.
  rmrtsqmono.2 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqmono.3 $e |- ( ph -> S <_ R ) $.
  $( Concentric closed squares are nested in the order of their positive
    radii. $)
  rmrtsqmono $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u S [,] ( -u S + ( 2
    x. S ) ) ) /\ ( Im ` z ) e. ( -u S [,] ( -u S + ( 2 x. S ) ) ) ) } C_ { z
    e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) /\ ( Im ` z )
    e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) } ) $=
    wph vz c2 cR cmul co c2 cS cmul co cS cneg cS cneg cR cneg cR cneg wph cS
      cneg cS cneg c2 cS cmul co caddc co cicc co cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wss cS cneg cS cicc co cR cneg cR cicc co wss wph cR
      cneg cr wcel cR cr wcel wa cR cneg cS cneg cle wbr cS cR cle wbr wa cS
      cneg cS cicc co cR cneg cR cicc co wss wph cR cneg cr wcel cR cr wcel
      wph cR wph cR rmrtsqmono.2 rpred renegcld wph cR rmrtsqmono.2 rpred jca
      wph cR cneg cS cneg cle wbr cS cR cle wbr wph cS cR cle wbr cR cneg cS
      cneg cle wbr rmrtsqmono.3 wph cS cR wph cS rmrtsqmono.1 rpred wph cR
      rmrtsqmono.2 rpred lenegd mpbid rmrtsqmono.3 jca cR cneg cR cS cneg cS
      iccss syl2anc wph cS cneg cS cneg c2 cS cmul co caddc co cicc co cS cneg
      cS cicc co cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg cR
      cicc co wph cS rmrtsqmono.1 rmrtcenterint wph cR rmrtsqmono.2
      rmrtcenterint sseq12d mpbird wph cS cneg cS cneg c2 cS cmul co caddc co
      cicc co cR cneg cR cneg c2 cR cmul co caddc co cicc co wss cS cneg cS
      cicc co cR cneg cR cicc co wss wph cR cneg cr wcel cR cr wcel wa cR cneg
      cS cneg cle wbr cS cR cle wbr wa cS cneg cS cicc co cR cneg cR cicc co
      wss wph cR cneg cr wcel cR cr wcel wph cR wph cR rmrtsqmono.2 rpred
      renegcld wph cR rmrtsqmono.2 rpred jca wph cR cneg cS cneg cle wbr cS cR
      cle wbr wph cS cR cle wbr cR cneg cS cneg cle wbr rmrtsqmono.3 wph cS cR
      wph cS rmrtsqmono.1 rpred wph cR rmrtsqmono.2 rpred lenegd mpbid
      rmrtsqmono.3 jca cR cneg cR cS cneg cS iccss syl2anc wph cS cneg cS cneg
      c2 cS cmul co caddc co cicc co cS cneg cS cicc co cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR cneg cR cicc co wph cS rmrtsqmono.1
      rmrtcenterint wph cR rmrtsqmono.2 rmrtcenterint sseq12d mpbird rmrtsqss
      $.
$}

${
  $d z R $.
  $d z A $.
  rmrtsqrad.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqrad.2 $e |- ( ph -> A e. { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R
    + ( 2 x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) } )
    $.
  $( A point of the centered square has squared modulus at most twice the
    squared radius. $)
  rmrtsqrad $p |- ( ph -> ( ( abs ` A ) ^ 2 ) <_ ( 2 x. ( R ^ 2 ) ) ) $=
    wph cA cR rmrtsqrad.1 wph cA cc wcel cA cre cfv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel cA cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa wph cA vz cv cre cfv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel cA cim cfv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa wa rmrtsqrad.2 vz cA c2 cR cmul co cR
      cneg cR cneg rmrtsqel sylib simpld wph cA cre cfv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR cneg cR cicc co wph cA cc wcel cA cre cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cA cim cfv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wph cA vz cv cre cfv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre
      cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel cA cim cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa wa rmrtsqrad.2 vz cA
      c2 cR cmul co cR cneg cR cneg rmrtsqel sylib simprld wph cR rmrtsqrad.1
      rmrtcenterint eleqtrd wph cA cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co cR cneg cR cicc co wph cA cc wcel cA cre cfv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel cA cim cfv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wph cA vz cv cre cfv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cA cim cfv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa wa rmrtsqrad.2 vz cA c2 cR
      cmul co cR cneg cR cneg rmrtsqel sylib simprrd wph cR rmrtsqrad.1
      rmrtcenterint eleqtrd rmrtsqbox $.
  $( The modulus of a point of the centered square is bounded by its side
    length. $)
  rmrtsqabs $p |- ( ph -> ( abs ` A ) <_ ( 2 x. R ) ) $=
    wph cA cR rmrtsqrad.1 wph cA cc wcel cA cre cfv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel cA cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa wph cA vz cv cre cfv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel cA cim cfv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa wa rmrtsqrad.2 vz cA c2 cR cmul co cR
      cneg cR cneg rmrtsqel sylib simpld wph vz cA cR rmrtsqrad.1 rmrtsqrad.2
      rmrtsqrad rmrtsqtwice $.
$}

${
  $d z A $.
  rmrtsqunitpt.1 $e |- ( ph -> A e. { z e. CC | ( ( Re ` z ) e. ( -u ( 1 / 2 )
    [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) /\ ( Im ` z ) e. ( -u ( 1 / 2
    ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ) } ) $.
  $( Every point of the centered square of side length one lies strictly
    inside the unit disk. $)
  rmrtsqunitpt $p |- ( ph -> A e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cA cc wcel cA cabs cfv c1 clt wbr wa cA cc0 c1 cabs cmin ccom cbl cfv
      co wcel wph cA cc wcel cA cabs cfv c1 clt wbr wph cA cc wcel cA cre cfv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel wa wph cA vz cv cre cfv c1 c2 cdiv
      co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre
      cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc
      co cicc co wcel cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel wa wa rmrtsqunitpt.1 vz cA c2
      c1 c2 cdiv co cmul co c1 c2 cdiv co cneg c1 c2 cdiv co cneg rmrtsqel
      sylib simpld wph cA cabs cfv c1 clt wbr cA cabs cfv c2 cexp co c1 c2
      cexp co clt wbr wph cA cabs cfv c2 cexp co c1 c1 c2 cexp co clt wph cA
      cabs cfv c2 cexp co c1 c2 cdiv co c1 wph cA cabs cfv wph cA wph cA cc
      wcel cA cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa wph cA vz cv
      cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      cA cc wcel cA cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel cA cim cfv c1 c2 cdiv co cneg c1
      c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa wa
      rmrtsqunitpt.1 vz cA c2 c1 c2 cdiv co cmul co c1 c2 cdiv co cneg c1 c2
      cdiv co cneg rmrtsqel sylib simpld abscld resqcld c1 c2 cdiv co cr wcel
      wph halfre a1i wph 1red wph cA cabs cfv c2 cexp co c2 c1 c2 cdiv co c2
      cexp co cmul co c1 c2 cdiv co cle wph vz cA c1 c2 cdiv co wph c1 c1 crp
      wcel wph 1rp a1i rphalfcld rmrtsqunitpt.1 rmrtsqrad wph c2 c1 c2 cdiv co
      c2 cexp co cmul co c2 c1 c2 cdiv co cmul co c1 c2 cdiv co cmul co c1 c1
      c2 cdiv co cmul co c1 c2 cdiv co wph c2 c1 c2 cdiv co c2 cexp co cmul co
      c2 c1 c2 cdiv co c1 c2 cdiv co cmul co cmul co c2 c1 c2 cdiv co cmul co
      c1 c2 cdiv co cmul co wph c1 c2 cdiv co c2 cexp co c1 c2 cdiv co c1 c2
      cdiv co cmul co c2 cmul wph c1 c2 cdiv co c1 c2 cdiv co cc wcel wph
      halfcn a1i sqvald oveq2d wph c2 c1 c2 cdiv co c1 c2 cdiv co wph 2cnd c1
      c2 cdiv co cc wcel wph halfcn a1i c1 c2 cdiv co cc wcel wph halfcn a1i
      mulassd eqtr4d wph c2 c1 c2 cdiv co cmul co c1 c1 c2 cdiv co cmul c2 c1
      c2 cdiv co cmul co c1 wceq wph 2thalfe1 a1i oveq1d wph c1 c2 cdiv co c1
      c2 cdiv co cc wcel wph halfcn a1i mullidd 3eqtrd breqtrd c1 c2 cdiv co
      c1 clt wbr wph halflt1 a1i lelttrd c1 c2 cexp co c1 wceq wph sq1 a1i
      breqtrrd wph cA cabs cfv c1 wph cA wph cA cc wcel cA cre cfv c1 c2 cdiv
      co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co
      wcel cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel wa wph cA vz cv cre cfv c1 c2 cdiv co cneg
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel wa wa rmrtsqunitpt.1 vz cA c2 c1 c2
      cdiv co cmul co c1 c2 cdiv co cneg c1 c2 cdiv co cneg rmrtsqel sylib
      simpld abscld wph 1red wph cA wph cA cc wcel cA cre cfv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul
      co caddc co cicc co wcel wa wph cA vz cv cre cfv c1 c2 cdiv co cneg c1
      c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vz cv cim
      cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc
      co cicc co wcel wa vz cc crab wcel cA cc wcel cA cre cfv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      cA cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul
      co caddc co cicc co wcel wa wa rmrtsqunitpt.1 vz cA c2 c1 c2 cdiv co
      cmul co c1 c2 cdiv co cneg c1 c2 cdiv co cneg rmrtsqel sylib simpld
      absge0d cc0 c1 cle wbr wph 0le1 a1i lt2sqd mpbird jca cA rmdkbel sylibr
      $.
$}

${
  $d z t $.
  $( The centered square of side length one lies in the open unit disk. $)
  rmrtsqunit $p |- { z e. CC | ( ( Re ` z ) e. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2
    ) + ( 2 x. ( 1 / 2 ) ) ) ) /\ ( Im ` z ) e. ( -u ( 1 / 2 ) [,] ( -u ( 1 /
    2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ) } C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) $=
    vt vz cv cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv c1 c2 cdiv co cneg c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab cc0 c1 cabs cmin ccom cbl cfv co vt cv vz cv cre cfv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel vz vt cv vt cv vz cv
      cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      id rmrtsqunitpt ssriv $.
$}

${
  $d z R $.
  rmrtsqunitd.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqunitd.2 $e |- ( ph -> R <_ ( 1 / 2 ) ) $.
  $( Every positive radius at most one half gives a centered square in the
    open unit disk. $)
  rmrtsqunitd $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + (
    2 x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) } C_ (
    0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vz cv cre cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel vz
      cv cim cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vz cc
      crab vz cv cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv c1 c2 cdiv co cneg c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab cc0 c1 cabs cmin ccom cbl cfv co wph vz c1 c2 cdiv co cR
      rmrtsqunitd.1 wph c1 c1 crp wcel wph 1rp a1i rphalfcld rmrtsqunitd.2
      rmrtsqmono vz cv cre cfv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel vz cv cim cfv c1 c2 cdiv co cneg
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel wa vz
      cc crab cc0 c1 cabs cmin ccom cbl cfv co wss wph vz rmrtsqunit a1i sstrd
      $.
$}
