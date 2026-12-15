// Run in the benchmark root with paths of the completed log files as arguments.
// Only job sizes are rebuilt. No scanning code or sequence filters are called.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Count = uint64_t;
static void require(bool ok, const string &s) {
    if (!ok) throw runtime_error(s);
}

struct Graph {
    ifstream input{"dag1-22-10", ios::binary};
    streamoff child0;
    vector<uint32_t> off;
    vector<Count> paths;
    vector<Count> job;
    size_t size() {
        size_t n;
        input.read(reinterpret_cast<char *>(&n), sizeof(n));
        return n;
    }
    Graph() {
        input.exceptions(ios::badbit | ios::failbit);
        auto children=size();
        child0=input.tellg();
        input.seekg(children*sizeof(uint32_t),ios::cur);
        require(size()==children,"arc counts disagree");
        input.seekg(children*sizeof(uint16_t),ios::cur);
        off.resize(size());
        input.read(reinterpret_cast<char *>(off.data()),off.size()*sizeof(uint32_t));
        paths.resize(size());
        input.read(reinterpret_cast<char *>(paths.data()),paths.size()*sizeof(Count));
        require(!paths.empty() && off.size()==paths.size()+1 && off.back()==children,
                "graph header mismatch");
        require(paths.back()==446006231418ULL,"graph root mismatch");
        split(paths.size()-1);
        require(job.size()==2797363,"job count mismatch");
        mt19937 engine{1987};
        for(size_t i=job.size(); i>1; --i)
            swap(job[i-1],job[engine()%i]);
        Count sum=0;
        for(Count &v:job) { Count k=v;v=sum;sum+=k; }
        job.push_back(sum);
        require(sum==paths.back(),"job sum mismatch");
    }
    void split(size_t node) {
        if(paths[node]<20000000) {job.push_back(paths[node]);return;}
        auto start=off[node], stop=off[node+1];
        require(start<stop && stop-start<=1024,"invalid outgoing edges");
        uint32_t children[1024];
        input.seekg(child0+streamoff(start)*sizeof(uint32_t));
        input.read(reinterpret_cast<char *>(children), (stop-start)*sizeof(uint32_t));
        Count total=0;
        for(size_t i=0;i<stop-start;i++) {
            require(children[i]>0 && children[i]<node,"invalid child");
            total+=paths[children[i]];
            split(children[i]);
        }
        require(total==paths[node],"child sum mismatch");
    }
};
struct Segment {
    size_t start,end;
    Count paths,canon,filtered;
    string file;
};

static size_t number(const string &s) {
    require(!s.empty() && s.find_first_not_of("0123456789")==string::npos,
            "invalid job number in file name");
    return stoull(s);
}

static Segment parse(const string &file, const Graph &g) {
    ifstream f(file);
    string base=file.substr(file.rfind('/')+1);
    require(base.size()>4&&base.substr(base.size()-4)==".log","expected .log file");
    base.resize(base.size()-4);
    size_t a=0,b=0;
    {
        auto tail=base.rfind('-');
        require(tail!=string::npos&&tail>0,"expected name-start-end.log");
        auto prev=base.rfind('-',tail-1);
        a=number(base.substr(prev+1,tail-(prev+1)));
        b=number(base.substr(tail+1));
    }
    require(a<b && b<g.job.size(),"invalid range in "+file);
    string line;
    require(bool(getline(f,line)) && line.rfind("jobs 2797363 paths 446006231418 after ",0)==0,
            "bad header in "+file);
    Count last=0,total=0,boards=0,calls=0;
    while(getline(f,line)) {
        if(line.empty())continue;
        istringstream row(line);
        Count done,goal,paths,canon,filtered,passed;
        string s,t,u,v,w,x,extra;
        double sec;
        require(bool(row>>done>>s>>goal>>t>>sec>>u>>paths>>v>>canon>>w>>filtered>>x>>passed)
                && !(row>>extra) && s=="of"&&t=="in"&&u=="paths"&&v=="canonical"&&w=="filtered"
                && x=="passed"&&sec>=0&&goal==b-a&&done<=goal&&last<done&&total<=paths
                && paths>=canon&&canon>=filtered&&canon>=boards&&filtered>=calls&&passed==0,"failed line in "+file+" "+line);
        last=done;
        total=paths;boards=canon;calls=filtered;
    }
    require(f.eof()&&last==b-a,"incomplete log "+file);
    require(total==g.job[b]-g.job[a],"unexpected interval path count in "+file);
    return {a,b,total,boards,calls,file};
}

int main(int argc,char **argv) try {
    Graph g;
    vector<Segment> shards;
    for(int i=1;i<argc;i++)shards.push_back(parse(argv[i],g));
    sort(shards.begin(),shards.end(),[](const auto &a,const auto &b){return a.start<b.start;});
    size_t next=0,jobs=0;
    Count total=0,boards=0,calls=0;
    for(auto &s:shards) {
        require(next<=s.start,"overlap near "+s.file);
        if(next<s.start)cout<<"gap ["<<next<<", "<<s.start<<")\n";
        cout<<s.file<<" ["<<s.start<<", "<<s.end<<") "<<s.paths<<" paths verified\n";
        next=s.end;
        jobs+=s.end-s.start;
        total+=s.paths;boards+=s.canon;calls+=s.filtered;
    }
    if(next<g.job.size()-1)cout<<"gap ["<<next<<", "<<g.job.size()-1<<")\n";
    cout<<jobs<<" / "<<g.job.size()-1<<" jobs, "<<total<<" / "<<g.paths.back()<<" paths\n";
    if(jobs!=g.job.size()-1 || total!=g.paths.back())return 2;
    cout<<boards<<" canonical, "<<calls<<" final calls, 0 successful placements.\n";
    cout<<"All recorded shard ranges and path totals agree.\n";
    return 0;
} catch (const exception &e) {
    cerr<<"Shard audit failed: "<<e.what()<<'\n';
    return 1;
}
