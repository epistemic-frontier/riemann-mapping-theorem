  $( At index one the radius is one third of the original half length. $)
  rmmbrad1 $p |- ( ( 1 / 2 ) / ( 3 ^ 1 ) ) = ( ( 1 / 2 ) / 3 ) $=
    c3 c1 cexp co c3 c1 c2 cdiv co cdiv c3 cc wcel c3 c1 cexp co c3 wceq 3cn
      c3 exp1 ax-mp oveq2i $.
${
  rmmbrads.1 $e |- ( ph -> N e. NN ) $.
  $( Every radius in the sequence is strictly positive. $)
  rmmbrads $p |- ( ph -> ( ( 1 / 2 ) / ( 3 ^ N ) ) e. RR+ ) $=
    wph c1 c2 cdiv co c3 cN cexp co wph c1 c2 cdiv co c1 c2 cdiv co cr wcel
      wph halfre a1i cc0 c1 c2 cdiv co clt wbr wph halfgt0 a1i elrpd wph c3 cN
      c3 crp wcel wph 3rp a1i wph cN rmmbrads.1 nnzd rpexpcld rpdivcld $.
  $( The geometric radii do not exceed the outer radius. $)
  rmmbradle $p |- ( ph -> ( ( 1 / 2 ) / ( 3 ^ N ) ) <_ ( 1 / 2 ) ) $=
    wph c1 c2 cdiv co c3 cN cexp co cdiv co c1 c2 cdiv co c1 cdiv co c1 c2
      cdiv co cle wph c1 c3 cN cexp co c1 c2 cdiv co c1 crp wcel wph 1rp a1i
      wph c3 cN c3 crp wcel wph 3rp a1i wph cN rmmbrads.1 nnzd rpexpcld c1 c2
      cdiv co cr wcel wph halfre a1i cc0 c1 c2 cdiv co cle wbr wph halfge0 a1i
      wph c3 cN c3 cr wcel wph 3re a1i wph cN rmmbrads.1 nnnn0d c1 c3 cle wbr
      wph 1le3 a1i expge1d lediv2ad wph c1 c2 cdiv co c1 c2 cdiv co cc wcel
      wph halfcn a1i div1d breqtrd $.
  $( Passing to the next index divides the radius by three. $)
  rmmbradstep $p |- ( ph -> ( ( 1 / 2 ) / ( 3 ^ ( N + 1 ) ) ) = ( ( ( 1 / 2 )
    / ( 3 ^ N ) ) / 3 ) ) $=
    wph c1 c2 cdiv co c3 cN c1 caddc co cexp co cdiv co c1 c2 cdiv co c3 cN
      cexp co c3 cmul co cdiv co c1 c2 cdiv co c3 cN cexp co cdiv co c3 cdiv
      co wph c3 cN c1 caddc co cexp co c3 cN cexp co c3 cmul co c1 c2 cdiv co
      cdiv wph c3 cN c3 cc wcel wph 3cn a1i wph cN rmmbrads.1 nnnn0d expp1d
      oveq2d wph c1 c2 cdiv co c3 cN cexp co c3 c1 c2 cdiv co cc wcel wph
      halfcn a1i wph c3 cN cexp co wph c3 cN c3 crp wcel wph 3rp a1i wph cN
      rmmbrads.1 nnzd rpexpcld rpcnd c3 cc wcel wph 3cn a1i wph c3 cN cexp co
      wph c3 cN c3 crp wcel wph 3rp a1i wph cN rmmbrads.1 nnzd rpexpcld rpne0d
      wph c3 c3 crp wcel wph 3rp a1i rpne0d divdiv1d eqtr4d $.
$}

${
  $d n E $.
  rmmbrad.1 $e |- ( ph -> E e. RR+ ) $.
  $( A sufficiently deep central subsquare has radius below any positive
    tolerance. $)
  rmmbrad $p |- ( ph -> E. n e. NN ( ( 1 / 2 ) / ( 3 ^ n ) ) < E ) $=
    wph cE crp wcel c1 c2 cdiv co c3 vn cv cexp co cdiv co cE clt wbr vn cn
      wrex rmmbrad.1 cE crp wcel c1 c2 cdiv co cE cdiv co c3 vn cv cexp co clt
      wbr vn cn wrex c1 c2 cdiv co c3 vn cv cexp co cdiv co cE clt wbr vn cn
      wrex cE crp wcel c1 c2 cdiv co cE cdiv co cr wcel c3 cr wcel c1 c3 clt
      wbr c1 c2 cdiv co cE cdiv co c3 vn cv cexp co clt wbr vn cn wrex cE crp
      wcel c1 c2 cdiv co cE cdiv co cE crp wcel c1 c2 cdiv co cE cE crp wcel
      c1 c2 cdiv co c1 c2 cdiv co cr wcel cE crp wcel halfre a1i cc0 c1 c2
      cdiv co clt wbr cE crp wcel halfgt0 a1i elrpd cE crp wcel id rpdivcld
      rpred c3 cr wcel cE crp wcel 3re a1i c1 c3 clt wbr cE crp wcel 1lt3 a1i
      c1 c2 cdiv co cE cdiv co c3 vn expnbnd syl3anc cE crp wcel c1 c2 cdiv co
      cE cdiv co c3 vn cv cexp co clt wbr c1 c2 cdiv co c3 vn cv cexp co cdiv
      co cE clt wbr vn cn cE crp wcel vn cv cn wcel wa c1 c2 cdiv co cE cdiv
      co c3 vn cv cexp co clt wbr c1 c2 cdiv co c3 vn cv cexp co cdiv co c1 c2
      cdiv co c1 c2 cdiv co cE cdiv co cdiv co clt wbr c1 c2 cdiv co c3 vn cv
      cexp co cdiv co cE clt wbr cE crp wcel vn cv cn wcel wa c1 c2 cdiv co cE
      cdiv co c3 vn cv cexp co c1 c2 cdiv co cE crp wcel c1 c2 cdiv co cE cdiv
      co crp wcel vn cv cn wcel cE crp wcel c1 c2 cdiv co cE cE crp wcel c1 c2
      cdiv co c1 c2 cdiv co cr wcel cE crp wcel halfre a1i cc0 c1 c2 cdiv co
      clt wbr cE crp wcel halfgt0 a1i elrpd cE crp wcel id rpdivcld adantr cE
      crp wcel vn cv cn wcel wa c3 vn cv c3 crp wcel cE crp wcel vn cv cn wcel
      wa 3rp a1i cE crp wcel vn cv cn wcel wa vn cv cE crp wcel vn cv cn wcel
      simpr nnzd rpexpcld cE crp wcel vn cv cn wcel wa c1 c2 cdiv co c1 c2
      cdiv co cr wcel cE crp wcel vn cv cn wcel wa halfre a1i cc0 c1 c2 cdiv
      co clt wbr cE crp wcel vn cv cn wcel wa halfgt0 a1i elrpd ltdiv2d cE crp
      wcel vn cv cn wcel wa c1 c2 cdiv co c1 c2 cdiv co cE cdiv co cdiv co cE
      c1 c2 cdiv co c3 vn cv cexp co cdiv co clt cE crp wcel vn cv cn wcel wa
      c1 c2 cdiv co cE c1 c2 cdiv co cc wcel cE crp wcel vn cv cn wcel wa
      halfcn a1i cE crp wcel vn cv cn wcel wa cE cE crp wcel vn cv cn wcel
      simpl rpcnd cE crp wcel vn cv cn wcel wa c1 c2 cdiv co cE crp wcel vn cv
      cn wcel wa c1 c2 cdiv co c1 c2 cdiv co cr wcel cE crp wcel vn cv cn wcel
      wa halfre a1i cc0 c1 c2 cdiv co clt wbr cE crp wcel vn cv cn wcel wa
      halfgt0 a1i elrpd rpne0d cE crp wcel vn cv cn wcel wa cE cE crp wcel vn
      cv cn wcel simpl rpne0d ddcand breq2d bitrd rexbidva mpbid syl $.
$}
