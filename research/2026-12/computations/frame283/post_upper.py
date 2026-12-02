from pathlib import Path
def patch(code,cap):
    def sub(a,b):
        nonlocal code
        assert code.count(a)==1,a
        code=code.replace(a,b)
    body=(Path(__file__).parent/'post.hpp').read_text().replace('FRAME_SHELL_UPPER',str(cap)+'ULL')
    sub('void check_frame(',body+'\nvoid check_frame(')
    sub('for (unsigned i=group+1;i<primes.size();i+=4) {','for (unsigned j=group;j<primes.size()-1;j+=4) { unsigned i=1+(13*j+9)%58;')
    sub('U mass=0, positive=0','U permitted=0,word=0,mass=0,positive=0')
    sub('mpz_class threshold(argv[3]);','mpz_class threshold(argv[3]);initpost(primes,std::stoull(argv[3]));')
    sub('if (dump_mass) hit.push_back(full);','int r=testpost(full);if(!r)continue;++count.permitted;if(r!=2)continue;++count.word; if (dump_mass) hit.push_back(full);')
    sub('band\\tmass\\tpositive','band\\tmass\\tpermitted\\tword\\tpositive')
    sub("<<x.mass<<'\\t'<<x.positive","<<x.mass<<'\\t'<<x.permitted<<'\\t'<<x.word<<'\\t'<<x.positive")
    sub('total.mass+=x.mass;','total.permitted+=x.permitted;total.word+=x.word;total.mass+=x.mass;')
    sub('<<" positive "<<total.positive','<<" mod8 "<<total.permitted<<" word "<<total.word<<" positive "<<total.positive')
    return code

